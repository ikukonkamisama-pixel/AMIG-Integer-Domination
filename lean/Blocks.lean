import OddLabels
namespace AMIG.Graph.Paired
set_option maxHeartbeats 2000000

theorem blockSupply (h g L : Nat) (hh : 0<h) (hg : 0<g)
    (dv : 2*h ∣ L) (large : space (h*g) ≤ L) :
    ∃ G : Simple, free G 2 2 (List.range L) (List.range L) ∧
      (∀ i, i<L → deg G (List.range L) i ≤ h*g) ∧
      (∀ i, i<L → ∀ c, c<h → g ≤ deg G (group L h c) i) := by
  let d := h*g
  have hd : 0<d := Nat.mul_pos hh hg
  have hd' : h≤d := Nat.le_mul_of_pos_right h hg
  obtain ⟨P,pr,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul (2*d) (by omega)
  have hp : 2<P := by omega
  have sz : 8*(2*h)*(P*P) ≤ L :=
    (Nat.mul_le_mul (by omega : 8*(2*h) ≤ 8*(2*d))
      (Nat.mul_le_mul (by omega : P≤4*d) (by omega : P≤4*d))).trans large
  let b := fun i => label P (2*h) (2*i+1)
  have sid : Sidon b d L := by
    intro i j k l hi hj hk hl e
    have v := labelSidon P (2*h) (2*d) L pr hp (by omega) lo sz
      (2*i+1) (2*j+1) (2*k+1) (2*l+1) (by omega) (by omega) (by omega) (by omega) e
    omega
  have sm (i : Nat) (hi : i<d) : b i<L := by
    have v := labelBound P (2*h) (2*i+1) hp (by omega) (by omega)
    unfold b
    rw [Nat.mul_assoc] at sz v
    omega
  refine ⟨sumGraph b d L,sumFree _ _ _ _ le_rfl sid,degreeMax _ _ _ _ le_rfl sm,?_⟩
  intro x hx c hc
  let r := (x/2+c)%h
  let idx := fun j => r+h*j
  let f := fun j => mate L x (b (idx j))
  have rh : r<h := Nat.mod_lt _ hh
  have cap (j : Nat) (hj : j<g) : idx j<d := by
    have t := Nat.mul_le_mul_left h (show j+1≤g by omega)
    rw [Nat.mul_succ] at t
    unfold idx d; omega
  have e (j : Nat) (hj : j<g) : (x+f j)%L=b (idx j) := mateEq L x _ hx (sm _ (cap j hj))
  have nd : ((List.range g).map f).Nodup := by
    apply distinctMap _ _ List.nodup_range
    intro i hi j hj w
    have a := List.mem_range.mp hi
    have z := List.mem_range.mp hj
    have eqb : b (idx i)=b (idx j) := by rw [← e i a,← e j z,w]
    have v := sid _ _ _ _ (cap i a) (cap i a) (cap j z) (cap j z) (by rw [eqb])
    exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel (show idx i=idx j from v.elim id id))
  have len : ((List.range g).map f).length=g := by simp
  refine le_trans (le_of_eq len.symm) (subsetLen nd ?_)
  intro y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  have t := List.mem_range.mp hj
  have fy : f j<L := Nat.mod_lt _ (by omega)
  have q : (x+f j)%(2*h)=2*r+1 := by
    rw [← Nat.mod_mod_of_dvd (x+f j) dv,e j t]
    unfold b label
    rw [show 2*(2*h)*baseCode P (2*idx j+1)=2*h*(2*baseCode P (2*idx j+1)) by ring,
      Nat.mul_add_mod,Nat.mod_mod,show 2*idx j+1=2*r+1+2*h*j by unfold idx; ring,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 2*r+1<2*h)]
  let z := 2*c+1-x%2
  have zs : z<2*h := by unfold z; omega
  have u : (x+z)%(2*h)=2*r+1 := by
    rw [show x+z=2*(x/2+c)+1 by unfold z; omega,← Nat.mod_add_mod,Nat.mul_mod_mul_left]
    exact Nat.mod_eq_of_lt (by change 2*r+1<2*h; omega)
  have zz : f j%(2*h)=z := by
    apply cancelMod (Nat.mod_lt _ (by omega : 0<2*h)) zs (Nat.mod_lt x (by omega : 0<2*h))
    rw [Nat.add_comm,Nat.add_comm z,← Nat.add_mod,Nat.mod_add_mod,q,u]
  have color : f j/2%h=c := by
    rw [← Nat.mod_mul_right_div_self,zz]
    unfold z; omega
  have ne : x≠f j := by
    intro a
    rw [← a,show x+x=2*x by omega,Nat.mul_mod_mul_left] at q
    omega
  exact List.mem_filter.mpr ⟨inGroup.mpr ⟨fy,color⟩,edgeSum.mpr ⟨ne,idx j,cap j t,e j t⟩⟩
#print axioms blockSupply
end AMIG.Graph.Paired
