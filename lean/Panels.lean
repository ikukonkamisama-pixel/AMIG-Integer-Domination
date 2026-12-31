import Paired
namespace AMIG.Graph.Paired
set_option maxHeartbeats 2000000

def tags (L h g i : Nat) := List.range' (L+i/2%h) g h
def panel (L h g u : Nat) : Mat := fun i j =>
  if i<L then (if j ∈ tags L h g i then u else 0) else 0
def blocks (L h g u : Nat) : Mat := fun i j =>
  panel L h g u i j + panel L h g u j i

theorem tagRule (L h g i j : Nat) (hh : 0<h) :
    j ∈ tags L h g i ↔ L≤j ∧ j<L+h*g ∧ (j-L)%h=i/2%h := by
  unfold tags
  rw [List.mem_range']
  have a := Nat.mod_lt (i/2) hh
  constructor
  · rintro ⟨k,hk,rfl⟩
    have b := Nat.mul_le_mul_left h (show k+1≤g by omega)
    rw [Nat.mul_succ] at b
    refine ⟨by omega,by omega,?_⟩
    rw [show L+i/2%h+h*k-L=i/2%h+h*k by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
  · rintro ⟨p,q,e⟩
    refine ⟨(j-L)/h,(Nat.div_lt_iff_lt_mul hh).mpr (by rw [Nat.mul_comm]; omega),?_⟩
    have b := Nat.mod_add_div (j-L) h
    rw [e] at b
    omega

theorem chargeList (X Z : V) (F : Nat → Nat) (u : Nat) (nd : Z.Nodup)
    (p : ∀ x ∈ Z, x ∈ X ∧ u ≤ F x) : Z.length*u ≤ sum X F := by
  let Y := X.filter (fun i => decide (u≤F i))
  have a : Z.length ≤ Y.length := by
    apply subsetLen nd
    intro i hi
    exact List.mem_filter.mpr ⟨(p i hi).1,decide_eq_true (p i hi).2⟩
  have b : sum Y (fun _ => u) ≤ sum Y F := le (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [con] at b
  exact Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.le_trans b (sub List.filter_sublist F))

theorem panelCost (L h g u : Nat) :
    mass (List.range (L+h*g)) (List.range (L+h*g)) (panel L h g u) ≤ L*(g*u) := by
  let X := List.range (L+h*g)
  have a : mass X X (panel L h g u) ≤ sum X (fun i => if i<L then g*u else 0) := by
    apply le; intro i _
    unfold panel
    by_cases p : i<L
    · simp only [if_pos p]
      let Z := tags L h g i
      have b : (X.filter (fun j => decide (j ∈ Z))).length ≤ Z.length :=
        subsetLen (List.nodup_range.sublist List.filter_sublist)
          (fun _ hj => of_decide_eq_true (List.mem_filter.mp hj).2)
      have e : sum X (fun j => if j ∈ Z then u else 0) =
          sum X (fun j => u*(if decide (j ∈ Z) then 1 else 0)) := by
        apply eq; intro j _; by_cases w : j ∈ Z <;> simp [w]
      rw [e,mul,unitSum,Nat.mul_comm]
      apply Nat.mul_le_mul_right
      simpa [Z,tags] using b
    · simp [p,con]
  have e : sum X (fun i => if i<L then g*u else 0) =
      sum X (fun i => (g*u)*(if decide (i<L) then 1 else 0)) := by
    apply eq; intro i _; by_cases p : i<L <;> simp [p]
  rw [e,mul,unitSum,Nat.mul_comm] at a
  have v : (X.filter (fun i => decide (i<L))).length ≤ (List.range L).length :=
    subsetLen (List.nodup_range.sublist List.filter_sublist)
      (fun _ hi => List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2))
  rw [List.length_range] at v
  exact Nat.le_trans a (Nat.mul_le_mul_right _ v)

theorem blockSide (G : Simple) (L h g u i j : Nat) (hh : 0<h) (hl : 0<L)
    (hi : i<L+h*g) (_hj : j<L+h*g)
    (sup : ∀ x, x<L → ∀ c, c<h → g ≤ deg G (group L h c) x) :
    g*u ≤ horiz (cone G L) (List.range (L+h*g)) (blocks L h g u) i j +
      (if i<L then blocks L h g u i j else 0) := by
  let Y := (List.range (L+h*g)).filter ((cone G L).edge j)
  change g*u ≤ sum Y _ + _
  by_cases p : i<L
  · have q : (tags L h g i).length*u ≤ sum (j::Y) (blocks L h g u i) := by
      apply chargeList _ _ _ _ (List.nodup_range' _ hh)
      intro v hv
      obtain ⟨a,b,_⟩ := (tagRule _ _ _ _ _ hh).mp hv
      constructor
      · by_cases e : j=v
        · simp [e]
        exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr b,
          by simp [cone,e,show ¬v<L by omega]⟩))
      · unfold blocks panel; rw [if_pos p,if_pos (show v ∈ tags L h g i from hv)]; omega
    rw [if_pos p,Nat.add_comm]
    simpa only [tags,List.length_range',sum] using q
  · let x := if j<L then j else 0
    let c := (i-L)%h
    let Z := (group L h c).filter (G.edge x)
    have low : g ≤ Z.length := sup x (by unfold x; split <;> omega) c (Nat.mod_lt _ hh)
    rw [if_neg p,Nat.add_zero]
    refine Nat.le_trans (Nat.mul_le_mul_right u low) (chargeList _ _ _ _
      ((List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist) ?_)
    intro v hv
    obtain ⟨a,b⟩ := List.mem_filter.mp hv
    obtain ⟨vl,vc⟩ := inGroup.mp a
    constructor
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega),?_⟩
      by_cases z : j<L
      · simpa [cone,vl,z,x] using b
      · simp [cone,z,show j≠v by omega]
    · have t := (tagRule L h g v i hh).mpr ⟨by omega,hi,vc.symm⟩
      simp [blocks,panel,p,vl,t]

theorem blockDom (G : Simple) (L h g u : Nat) (hh : 0<h) (hg : 0<g) (hl : 0<L)
    (sup : ∀ x, x<L → ∀ c, c<h → g ≤ deg G (group L h c) x) :
    Dom (cone G L) (cone G L) (List.range (L+h*g)) (List.range (L+h*g))
      (blocks L h g u) (2*(g*u)) := by
  intro i xi j xj
  have hi := List.mem_range.mp xi
  have hj := List.mem_range.mp xj
  have a := blockSide G L h g u i j hh hl hi hj sup
  have b := blockSide G L h g u j i hh hl hj hi sup
  have e : flip (blocks L h g u) = blocks L h g u := by funext x y; exact Nat.add_comm _ _
  rw [e]
  rw [show blocks L h g u j i=blocks L h g u i j from Nat.add_comm _ _] at b
  constructor
  · have v := Nat.le_mul_of_pos_left u hg
    unfold blocks panel; repeat' first | split | omega
  · by_cases p : i<L
    · by_cases q : j<L
      · have z : blocks L h g u i j = 0 := by
          simp [blocks,panel,p,q,tagRule _ _ _ _ _ hh,show ¬L≤i by omega,show ¬L≤j by omega]
        rw [z] at a b ⊢; simp only [ite_self,Nat.add_zero] at a b; omega
      · rw [if_pos p] at a; rw [if_neg q] at b; omega
    · rw [if_neg p] at a; split at b <;> omega
end AMIG.Graph.Paired
