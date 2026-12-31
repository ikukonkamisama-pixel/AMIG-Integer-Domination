import Join
namespace AMIG.Graph.Paired
def group (L h c : Nat) := (List.range L).filter (fun i => decide (i/2%h=c))
theorem inGroup {i L h c : Nat} : i ∈ group L h c ↔ i<L ∧ i/2%h=c := by simp [group]
set_option maxHeartbeats 1500000

def arm (L M h a : Nat) : Mat := fun i j =>
  if i<L then (if j=M+i/2%h then a else 0) else 0

def board (L M d h a b : Nat) : Mat := fun i j =>
  arm L M h a i j + arm M L d b j i

theorem armCost (L M h a d t : Nat) :
    mass (List.range (L+d)) (List.range t) (arm L M h a) ≤ L*a := by
  let f := fun i => sum (List.range t) (arm L M h a i)
  have e : sum (List.range (L+d)) f ≤
      sum (List.range (L+d)) (fun i => if i<L then a else 0) := by
    apply le
    intro i _
    unfold f arm
    by_cases u : i<L
    · simpa [u] using diagonalSum (List.range t) List.nodup_range (M+i/2%h) a
    · simp [u,con]
  have v : sum (List.range (L+d)) (fun i => if i<L then a else 0) ≤ L*a := by
    clear e
    induction d with
    | zero =>
      rw [← show sum (List.range L) (fun _ => a) = L*a by simp [con]]
      apply le; intro i _; split <;> omega
    | succ d ih =>
      rw [← Nat.add_assoc,List.range_succ]
      have app (l : V) (x : Nat) (g : Nat → Nat) : sum (l++[x]) g = sum l g + g x := by
        induction l with
        | nil => simp [sum]
        | cons i l ih => simp only [List.cons_append,sum,ih,Nat.add_assoc]
      rw [app,if_neg (by omega : ¬L+d<L),Nat.add_zero]
      exact ih
  exact Nat.le_trans e v

theorem boardCost (L M d h a b : Nat) :
    mass (List.range (L+d)) (List.range (M+h)) (board L M d h a b) ≤ L*a+M*b := by
  have t := armCost M L d b h (L+d)
  rw [turn] at t
  unfold mass board
  simp only [add]
  exact Nat.add_le_add (armCost L M h a d (M+h)) t

def Supply (G : Simple) (L h a b : Nat) :=
  (∀ i, i<L → ∀ c, c<h → b ≤ deg G (group L h c) i * a) ∧
  (∀ c, c<h → a+b ≤ (group L h c).length * a)

theorem quota (G : Simple) (L M d h a b i j : Nat)
    (_hh : 0<h) (_hi : i<L+d) (hj : j<M+h)
    (supply : Supply G L h a b) :
    (if j<M then 0 else if i<L then b else a+b) ≤
      horiz (cone G L) (List.range (L+d)) (flip (board L M d h a b)) j i := by
  by_cases v : j<M
  · simp [v]
  let c := j-M
  have hc : c<h := by unfold c; omega
  let Y := (List.range (L+d)).filter ((cone G L).edge i)
  let S := if i<L then (group L h c).filter (G.edge i) else group L h c
  have low : (if i<L then b else a+b) ≤ S.length*a := by
    unfold S
    split
    next t => exact supply.1 i t c hc
    next => exact supply.2 c hc
  have nd : S.Nodup := by
    have z : (group L h c).Nodup := List.nodup_range.sublist List.filter_sublist
    unfold S; split
    · exact z.sublist List.filter_sublist
    · exact z
  have t : S.length ≤ (Y.filter (fun x => decide (a ≤ board L M d h a b x j))).length := by
    apply subsetLen nd
    intro x hx
    have g : x ∈ group L h c ∧ (i<L → G.edge i x = true) := by
      unfold S at hx
      split at hx
      · exact ⟨(List.mem_filter.mp hx).1,fun _ => (List.mem_filter.mp hx).2⟩
      next e => exact ⟨hx,fun z => False.elim (e z)⟩
    obtain ⟨xl,xe⟩ := inGroup.mp g.1
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega),?_⟩
      by_cases z : i<L
      · simpa [cone,z,xl] using g.2 z
      · simp [cone,z,show i≠x by omega]
    · have w : j=M+x/2%h := by rw [xe]; unfold c; omega
      simp [board,arm,xl,w]
  let F := fun x => board L M d h a b x j
  let Z := Y.filter (fun x => decide (a ≤ F x))
  have u : sum Z (fun _ => a) ≤ sum Z F :=
    le (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  rw [con] at u
  rw [if_neg v]
  exact Nat.le_trans low (Nat.le_trans (Nat.mul_le_mul_right a t) (Nat.le_trans u (sub List.filter_sublist F)))

theorem directArm (G : Simple) (L M d h a b i j : Nat) (hd : 0<d)
    (hi : i<L) (hj : j<M) :
    b ≤ horiz (cone G L) (List.range (L+d)) (flip (board L M d h a b)) j i := by
  have u := Nat.mod_lt (j/2) hd
  refine Nat.le_trans ?_ (oneSum _ _ (L+j/2%d) ?_)
  · simp [flip,board,arm,hj]
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [cone,hi,show i≠L+j/2%d by omega]⟩

theorem boardDom (G H : Simple) (L M d h a b : Nat) (hd : 0<d) (hh : 0<h)
    (p : Supply G L h a b) (q : Supply H M d b a) :
    Dom (cone G L) (cone H M) (List.range (L+d)) (List.range (M+h))
      (board L M d h a b) (a+b) := by
  intro i xi j yj
  have hi := List.mem_range.mp xi
  have hj := List.mem_range.mp yj
  constructor
  · unfold board arm; repeat' first | split | omega
  have e : flip (board M L h d b a) = board L M d h a b := by
    funext x y; simp [flip,board,Nat.add_comm]
  have x := quota G L M d h a b i j hh hi hj p
  have y := quota H M L h d b a j i hd hj hi q
  rw [e] at y
  by_cases il : i<L
  · by_cases jm : j<M
    · have u := directArm G L M d h a b i j hd il jm
      have v := directArm H M L h d b a j i hh jm il
      rw [e] at v
      omega
    · have z : a ≤ board L M d h a b i j + horiz (cone H M) (List.range (M+h)) (board L M d h a b) i j := by
        by_cases w : j=M+i/2%h
        · simp [board,arm,il,w] <;> omega
        · have t := Nat.mod_lt (i/2) hh
          have u := oneSum ((List.range (M+h)).filter ((cone H M).edge j))
            (board L M d h a b i) (M+i/2%h) (List.mem_filter.mpr
              ⟨List.mem_range.mpr (by omega),by simp [cone,jm,w]⟩)
          unfold horiz
          exact Nat.le_trans (by simp [board,arm,il]) (Nat.le_trans u (Nat.le_add_left _ _))
      simp only [if_neg jm,if_pos il] at x
      omega
  · by_cases jm : j<M
    · have z : b ≤ board L M d h a b i j + horiz (cone G L) (List.range (L+d)) (flip (board L M d h a b)) j i := by
        by_cases w : i=L+j/2%d
        · simp [board,arm,jm,w] <;> omega
        · have t := Nat.mod_lt (j/2) hd
          have u := oneSum ((List.range (L+d)).filter ((cone G L).edge i))
            (flip (board L M d h a b) j) (L+j/2%d) (List.mem_filter.mpr
              ⟨List.mem_range.mpr (by omega),by simp [cone,il,w]⟩)
          unfold horiz
          exact Nat.le_trans (by simp [flip,board,arm,jm]) (Nat.le_trans u (Nat.le_add_left _ _))
      simp only [if_neg il,if_pos jm] at y
      omega
    · simp only [if_neg jm,if_neg il] at x
      omega
end AMIG.Graph.Paired
