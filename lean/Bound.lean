import Groups
namespace AMIG.Graph
set_option maxHeartbeats 1500000

theorem groupTotal (G : Simple) (L h p x : Nat) (_hh : 0<h)
    (low : ∀ c, c<h → p ≤ deg G (group L h c) x) :
    h*p ≤ deg G (List.range L) x := by
  let f := fun c i : Nat => if i%h=c then 1 else 0
  let Y := (List.range L).filter (G.edge x)
  have t : sum (List.range h) (fun _ => p) ≤
      sum (List.range h) (fun c => sum Y (f c)) := by
    apply le
    intro c hc
    refine (low c (List.mem_range.mp hc)).trans ?_
    have a : sum Y (f c) = (Y.filter (fun i => decide (i%h=c))).length := by
      simpa [f] using unitSum Y (fun i => decide (i%h=c))
    rw [a]
    apply subsetLen (List.nodup_range.sublist (List.filter_sublist.trans List.filter_sublist))
    intro i hi
    obtain ⟨u,v⟩ := List.mem_filter.mp hi
    obtain ⟨w,z⟩ := List.mem_filter.mp u
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨w,v⟩,z⟩
  rw [con,List.length_range,exchange _ _ f] at t
  have b : sum Y (fun j => sum (List.range h) (fun i => f i j)) ≤ sum Y (fun _ => 1) := by
    apply le
    intro j _
    simpa [f,eq_comm] using diagonalSum (List.range h) List.nodup_range (j%h) 1
  rw [con,Nat.mul_one] at b
  exact t.trans b

theorem localPairs (G : Simple) (L q : Nat) (pos : 0<L) (hq : 0<q)
    (ban : free G 2 2 (List.range L) (List.range L))
    (low : ∀ i, i<L → q ≤ deg G (List.range L) i) :
    1+q*(q-1) ≤ L := by
  let Y := List.range L
  let S := Y.filter (G.edge 0)
  have zero : 0 ∈ Y := List.mem_range.mpr pos
  have common (j : Nat) (hj : j ∈ Y) (ne : j ≠ 0) : deg G S j ≤ 1 := by
    obtain ⟨z,hz,l,v⟩ := embed [0,j] Y (by simp [Ne.symm ne]) (by simp [List.cons_subset,zero,hj])
    apply Nat.le_of_lt_succ
    apply ban z _ hz (List.filter_sublist.trans List.filter_sublist) l
    intro i hi w hw
    obtain ⟨a,b⟩ := List.mem_filter.mp hw
    have u := v hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl
    · exact (List.mem_filter.mp a).2
    · exact b
  have a : sum S (fun _ => q) ≤ sum S (deg G Y) :=
    le (fun i hi => low i (List.mem_range.mp (List.mem_filter.mp hi).1))
  have tr : sum S (deg G Y) = sum Y (deg G S) := by
    simpa [con,deg] using cross G S Y (fun _ => 1)
  have b : sum Y (deg G S) ≤ sum Y (fun j => 1 + (if j=0 then S.length-1 else 0)) := by
    apply le
    intro j hj
    by_cases e : j=0
    · rw [if_pos e]
      have u : deg G S j ≤ S.length := List.filter_sublist.length_le
      omega
    · exact (common j hj e).trans (by omega)
  rw [con,tr] at a
  rw [add,con,center _ _ List.nodup_range,if_pos zero] at b
  have u : q ≤ S.length := low 0 pos
  have m := Nat.mul_le_mul_right (q-1) u
  rw [Nat.mul_sub S.length,Nat.mul_one] at m
  have len : Y.length=L := List.length_range
  omega

theorem groupedNecessary (G : Simple) (L h p : Nat) (pos : 0<L) (hh : 0<h) (hp : 0<p)
    (ban : free G 2 2 (List.range L) (List.range L))
    (low : ∀ x, x<L → ∀ c, c<h → p ≤ deg G (group L h c) x) :
    1+h*p*(h*p-1) ≤ L :=
  localPairs G L (h*p) pos (Nat.mul_pos hh hp) ban
    (fun x hx => groupTotal G L h p x hh (low x hx))

#print axioms groupedNecessary
end AMIG.Graph
