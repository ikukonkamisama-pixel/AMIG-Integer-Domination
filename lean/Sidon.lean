import AMIG_quadratic

namespace AMIG.Graph
set_option maxHeartbeats 1000000

def Sidon (b : Nat → Nat) (u M : Nat) : Prop :=
  ∀ i j k l, i<u → j<u → k<u → l<u →
    (b i+b j)%M = (b k+b l)%M → i=k ∨ i=l

def sumGraph (b : Nat → Nat) (u M : Nat) : Simple where
  edge x y := decide (x≠y) && (List.range u).any (fun i => decide ((x+y)%M=b i))
  sym x y := by simp [ne_comm, Nat.add_comm]
  loop x := by simp

theorem edgeSum {b : Nat → Nat} {u M x y : Nat} :
    (sumGraph b u M).edge x y = true ↔ x≠y ∧ ∃ i, i<u ∧ (x+y)%M=b i := by
  simp [sumGraph,List.any_eq_true]

theorem cancelMod {x y z m : Nat} (hx : x<m) (hy : y<m) (hz : z<m)
    (e : (x+z)%m=(y+z)%m) : x=y := by
  have p (i : Nat) (hi : i<m) :
      (i+z)%m = i+z ∨ (i+z)%m+m=i+z := by
    by_cases g : i+z<m
    · exact Or.inl (Nat.mod_eq_of_lt g)
    · right
      rw [Nat.mod_eq_sub_mod (by omega : m≤i+z), Nat.mod_eq_of_lt (by omega : i+z-m<m)]
      omega
  have a := p x hx
  have c := p y hy
  omega

theorem sumFree (b : Nat → Nat) (u M L : Nat) (leM : L ≤ M)
    (sid : Sidon b u M) : free (sumGraph b u M) 2 2 (List.range L) (List.range L) := by
  intro a c ha hc len p
  apply Classical.byContradiction
  intro fail
  have da := List.nodup_range.sublist ha
  have dc := List.nodup_range.sublist hc
  match a,c with
  | [x,y], v::w::l =>
    have xy : x≠y := by simpa using da
    have vw : v≠w := fun e => (List.nodup_cons.mp dc).1 (by simp [e])
    have hx := Nat.lt_of_lt_of_le (List.mem_range.mp (ha.subset (show x ∈ [x,y] by simp))) leM
    have hy := Nat.lt_of_lt_of_le (List.mem_range.mp (ha.subset (show y ∈ [x,y] by simp))) leM
    have hv := Nat.lt_of_lt_of_le (List.mem_range.mp (hc.subset (show v ∈ v::w::l by simp))) leM
    have hw := Nat.lt_of_lt_of_le (List.mem_range.mp (hc.subset (show w ∈ v::w::l by simp))) leM
    obtain ⟨i,hi,e⟩ := (edgeSum.mp (p x (by simp) v (by simp))).2
    obtain ⟨j,hj,f⟩ := (edgeSum.mp (p y (by simp) w (by simp))).2
    obtain ⟨k,hk,g⟩ := (edgeSum.mp (p x (by simp) w (by simp))).2
    obtain ⟨a',ha',t⟩ := (edgeSum.mp (p y (by simp) v (by simp))).2
    have z : (b i+b j)%M=(b k+b a')%M := by
      rw [← e,← f,← g,← t,← Nat.add_mod,← Nat.add_mod,show x+v+(y+w)=x+w+(y+v) by omega]
    rcases sid i j k a' hi hj hk ha' z with rfl|rfl
    · exact vw (cancelMod hv hw hx (by rw [Nat.add_comm v,Nat.add_comm w,e,g]))
    · exact xy (cancelMod hx hy hv (e.trans t.symm))
  | [], _ => simp at len
  | [_], _ => simp at len
  | _::_::_::_, _ => simp at len
  | _, [] => simp at fail
  | _, [_] => simp at fail

def mate (M x z : Nat) := (z+M-x)%M

theorem mateEq (M x z : Nat) (hx : x<M) (hz : z<M) : (x+mate M x z)%M=z := by
  unfold mate
  rw [Nat.add_mod_mod,show x+(z+M-x)=z+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hz]

theorem distinctMap (l : V) (g : Nat → Nat) (nd : l.Nodup)
    (inj : ∀ i ∈ l, ∀ j ∈ l, g i=g j → i=j) : (l.map g).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne e => ne (inj i hi j hj e)) nd

theorem subsetLen {x y : V} (nd : x.Nodup) (p : x ⊆ y) : x.length ≤ y.length := by
  obtain ⟨z,s,e,_⟩ := embed x y nd p
  exact e ▸ s.length_le

def group (L h c : Nat) := (List.range L).filter (fun i => decide (i%h=c))

theorem inGroup {i L h c : Nat} :
    i ∈ group L h c ↔ i<L ∧ i%h=c := by simp [group]

theorem degreeMax (b : Nat → Nat) (u M L : Nat) (lm : L ≤ M)
    (small : ∀ i, i<u → b i<M) (x : Nat) (hx : x<L) :
    deg (sumGraph b u M) (List.range L) x ≤ u := by
  let v := (List.range u).map (fun i => mate M x (b i))
  have len : v.length=u := by simp [v]
  conv => rhs; rw [← len]
  apply subsetLen (List.nodup_range.sublist List.filter_sublist)
  intro j hj
  obtain ⟨a,h⟩ := List.mem_filter.mp hj
  obtain ⟨i,hi,e⟩ := (edgeSum.mp h).2
  have p := Nat.lt_of_lt_of_le hx lm
  have t : mate M x (b i)<M := Nat.mod_lt _ (by omega)
  have q := Nat.lt_of_lt_of_le (List.mem_range.mp a) lm
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact cancelMod t q p (by rw [Nat.add_comm _ x,Nat.add_comm j x,mateEq M x _ p (small i hi),e])

theorem groupDegree (b : Nat → Nat) (h p M L : Nat) (hp : 0<h)
    (lm : L ≤ M) (ml : M < L+h) (dv : h ∣ M)
    (sid : Sidon b (h*(p+h)) M) (small : ∀ i, i<h*(p+h) → b i<M)
    (res : ∀ i, b i%h=i%h) (x c : Nat) (hx : x<L) (hc : c<h) :
    p ≤ deg (sumGraph b (h*(p+h)) M) (group L h c) x := by
  let r := (x+c)%h
  let idx := fun t => r+h*t
  let f := fun t => mate M x (b (idx t))
  let l := (List.range (p+h)).map f
  have xm : x<M := by omega
  have rh : r<h := Nat.mod_lt _ hp
  have ii (t : Nat) (ht : t<p+h) : idx t < h*(p+h) := by
    have a := Nat.mul_le_mul_left h (show t+1 ≤ p+h by omega)
    rw [Nat.mul_succ] at a
    unfold idx
    omega
  have e (t : Nat) (ht : t<p+h) : (x+f t)%M=b (idx t) := mateEq M x _ xm (small _ (ii t ht))
  have nd : l.Nodup := by
    apply distinctMap _ _ List.nodup_range
    intro i hi j hj z
    have a := List.mem_range.mp hi
    have d := List.mem_range.mp hj
    have q : b (idx i)=b (idx j) := by rw [← e i a,← e j d,z]
    have v := sid _ _ _ _ (ii i a) (ii i a) (ii j d) (ii j d) (by rw [q])
    have w : idx i=idx j := v.elim id id
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel w)
  let ok := fun j => decide (j<L ∧ j≠x)
  have good : (l.filter ok).length ≤ deg (sumGraph b (h*(p+h)) M) (group L h c) x := by
    apply subsetLen (nd.sublist List.filter_sublist)
    intro j hj
    obtain ⟨a,v⟩ := List.mem_filter.mp hj
    obtain ⟨m,n⟩ := of_decide_eq_true v
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp a
    have t0 := List.mem_range.mp ht
    have z := e t t0
    have u : (x+f t)%h=(x+c)%h := by
      rw [← Nat.mod_mod_of_dvd (x+f t) dv,z,res]
      unfold idx
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rh]
    have y : f t%h=c := by
      apply cancelMod (Nat.mod_lt _ hp) hc (Nat.mod_lt x hp)
      rw [Nat.add_comm,Nat.add_comm c,← Nat.add_mod,Nat.mod_add_mod,u]
    exact List.mem_filter.mpr ⟨inGroup.mpr ⟨m,y⟩,edgeSum.mpr ⟨Ne.symm n,idx t,ii t t0,z⟩⟩
  have bad : (l.filter (fun i => !ok i)).length ≤ (x::List.range' L (M-L)).length := by
    apply subsetLen (nd.sublist List.filter_sublist)
    intro j hj
    obtain ⟨a,v⟩ := List.mem_filter.mp hj
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp a
    have q : f t<M := Nat.mod_lt _ (by omega)
    simp [ok] at v
    rw [List.mem_cons,List.mem_range'_1]
    omega
  rw [List.length_cons,List.length_range'] at bad
  have n := plen l ok
  have len : l.length=p+h := by simp [l]
  omega

#print axioms groupDegree
end AMIG.Graph
