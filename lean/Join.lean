import Sidon
namespace AMIG.Graph
set_option maxHeartbeats 1500000

def cone (G : Simple) (L : Nat) : Simple where
  edge i j := if i<L ∧ j<L then G.edge i j else decide (i≠j)
  sym i j := by simp [and_comm,G.sym,ne_comm]
  loop i := by simp [G.loop]

def outerList (L : Nat) (a : V) := a.filter (fun i => decide (i<L))
def hubs (L : Nat) (a : V) := a.filter (fun i => !decide (i<L))

theorem cutSize {a : V} {L c : Nat} (ha : a.Sublist (List.range (L+c))) :
    (outerList L a).length + (hubs L a).length = a.length ∧
    (hubs L a).length ≤ c ∧ (outerList L a).Sublist (List.range L) := by
  refine ⟨(plen a (fun i => decide (i<L))).symm,?_,?_⟩
  · have t : (hubs L a).length ≤ (List.range' L c).length := by
      apply subsetLen ((List.nodup_range.sublist ha).sublist List.filter_sublist)
      intro i hi
      obtain ⟨u,v⟩ := List.mem_filter.mp hi
      have b := List.mem_range.mp (ha.subset u)
      simp at v
      rw [List.mem_range'_1]; omega
    simpa using t
  · have t := ha.filter (fun i => decide (i<L))
    rw [List.range_add] at t
    have e : (List.range L).filter (fun i => decide (i<L)) = List.range L := List.filter_eq_self.mpr (by intro i hi; exact decide_eq_true (List.mem_range.mp hi))
    rw [List.filter_append,e,(List.filter_eq_nil_iff (l := (List.range c).map (fun x => L+x))).mpr (by intro i hi; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi; simp),List.append_nil] at t
    exact t

theorem oneSide {G : Simple} {L c r s : Nat} {a b : V}
    (ha : a.Sublist (List.range (L+c))) (hb : b.Sublist (List.range (L+c)))
    (hr : r ≤ a.length) (hs : s ≤ b.length) (cr : c<r)
    (bound : c+1<r ∨ ∀ i, i<L → deg G (List.range L) i < s)
    (crossing : ∀ i ∈ a, ∀ j ∈ b, (cone G L).edge i j = true) :
    2 ≤ (outerList L a).length := by
  obtain ⟨u,v,_⟩ := cutSize ha
  by_cases t : c+1<r
  · omega
  apply Classical.byContradiction
  intro bad
  have z : (hubs L a).length = c := by omega
  have inside (j : Nat) (hj : j ∈ b) : j<L := by
    apply Classical.byContradiction; intro out
    have nj : j ∉ a := by
      intro w
      have e := crossing j w j hj
      rw [(cone G L).loop] at e
      contradiction
    have nd : (j::hubs L a).Nodup := List.nodup_cons.mpr
      ⟨fun w => nj (List.mem_filter.mp w).1,(List.nodup_range.sublist ha).sublist List.filter_sublist⟩
    have q : (j::hubs L a).length ≤ (List.range' L c).length := by
      apply subsetLen nd
      intro i hi
      rw [List.mem_range'_1]
      rcases List.mem_cons.mp hi with rfl|h
      · have e := List.mem_range.mp (hb.subset hj); omega
      obtain ⟨w,e⟩ := List.mem_filter.mp h
      have f := List.mem_range.mp (ha.subset w)
      simp at e; omega
    simp [z] at q; omega
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0<(outerList L a).length by omega)
  obtain ⟨w,e⟩ := List.mem_filter.mp hi
  have il : i<L := of_decide_eq_true e
  have q : b.length ≤ deg G (List.range L) i := by
    apply subsetLen (List.nodup_range.sublist hb)
    intro j hj
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (inside j hj),
      by simpa [cone,il,inside j hj] using crossing i w j hj⟩
  have f := bound.resolve_left t i il
  omega

theorem coneFree (G : Simple) (L c r s : Nat) (cr : c<r) (rs : r≤s)
    (ban : free G 2 2 (List.range L) (List.range L))
    (bound : c+1<r ∨ ∀ i, i<L → deg G (List.range L) i < s) :
    free (cone G L) r s (List.range (L+c)) (List.range (L+c)) := by
  intro a b ha hb len e
  apply Classical.byContradiction
  intro t
  have u := oneSide ha hb (Nat.le_of_eq len.symm) (Nat.le_of_not_gt t) cr bound e
  have v : 2 ≤ (outerList L b).length := by
    by_cases g : c+1<s
    · obtain ⟨x,y,_⟩ := cutSize hb; omega
    have eqs : s=r := by omega
    subst s
    exact oneSide hb ha (by omega) (Nat.le_of_eq len.symm) cr bound (fun j hj i hi => by
      rw [(cone G L).sym]; exact e i hi j hj)
  have q := ban ((outerList L a).take 2) (outerList L b)
    ((List.take_sublist _ _).trans (cutSize ha).2.2) (cutSize hb).2.2
    (by rw [List.length_take,Nat.min_eq_left u]) (by
      intro i hi j hj
      obtain ⟨x,y⟩ := List.mem_filter.mp (List.mem_of_mem_take hi)
      obtain ⟨w,z⟩ := List.mem_filter.mp hj
      simpa [cone,of_decide_eq_true y,of_decide_eq_true z] using e i x j w)
  omega
end AMIG.Graph
