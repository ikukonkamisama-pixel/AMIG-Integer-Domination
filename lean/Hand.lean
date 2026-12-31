import Balanced
namespace AMIG.Graph
set_option maxHeartbeats 2500000

theorem weightedEven (G : Simple) (X : V) (f : Nat → Nat) :
    sum X (fun i => f i * sum (X.filter (G.edge i)) f) % 2 = 0 := by
  induction X with
  | nil => rfl
  | cons x l ih =>
    have e : sum l (fun i => f i * sum ((x::l).filter (G.edge i)) f) =
        f x * sum (l.filter (G.edge x)) f + sum l (fun i => f i * sum (l.filter (G.edge i)) f) := by
      have t : sum (l.filter (G.edge x)) f = sum l (fun i => if G.edge x i then f i else 0) := by
        clear ih
        induction l with
        | nil => rfl
        | cons j l h => cases w : G.edge x j <;> simp [sum,w,h]
      rw [t,← mul,← add]
      apply eq
      intro i _
      cases w : G.edge i x <;> simp [G.sym x i,w,sum,Nat.mul_add,Nat.mul_comm (f i) (f x)]
    rw [sum,e]
    simp only [List.filter_cons,G.loop,Bool.false_eq_true,↓reduceIte]
    omega

theorem colRule (G : Simple) (I : V) (f : Nat → Nat) (t : Nat)
    (bound : ∀ i ∈ I, deg G I i ≤ 2)
    (low : ∀ i ∈ I, t ≤ sum (I.filter (G.edge i)) f) :
    I.length*t ≤ 2*sum I f ∧
    (2*sum I f ≤ I.length*t → (sum I f*t)%2=0) := by
  have v : sum I (fun i => sum (I.filter (G.edge i)) f) ≤ 2*sum I f := by
    rw [cross,← mul]
    apply le
    intro i hi
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (bound i hi)
  have u := le low
  rw [con] at u
  refine ⟨Nat.le_trans u v,?_⟩
  intro w
  have b : sum I (fun i => sum (I.filter (G.edge i)) f) ≤ sum I (fun _ => t) := by
    rw [con]; omega
  have e : sum I (fun i => f i * sum (I.filter (G.edge i)) f) = t*sum I f := by
    rw [← mul]; apply eq; intro i hi
    rw [← tightPoint low b i hi,Nat.mul_comm]
  have y := weightedEven G I f
  rw [e,Nat.mul_comm] at y
  exact y

theorem parityForced (G H : Simple) (x y A B : V) (f : Mat) (t : Nat)
    (r : (centers H y B).length=2)
    (de : ∀ i ∈ outer G x A, deg G (outer G x A) i ≤ 2)
    (m : ∀ i ∈ outer G x A, row f y i = t)
    (z : ∀ i ∈ centers G x A, ∀ j ∈ centers H y B, f i j = 0)
    (dom : Dom G H x y f (t+t)) :
    t%2=0 ∨ (outer G x A).length%4=0 := by
  let I := outer G x A
  let C := centers H y B
  have both (j : Nat) (hj : j ∈ C) :
      I.length*t ≤ 2*sum I (flip f j) ∧
      (2*sum I (flip f j) ≤ I.length*t → (sum I (flip f j)*t)%2=0) := by
    apply colRule G I _ t de
    intro i hi
    have v := (dom i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1).2
    have u := own H y j (List.mem_filter.mp hj).1 (f i)
    have a := m i hi
    unfold row horiz at *
    have e := part (x.filter (G.edge i)) (heavy G A) (flip f j)
    have zero : sum ((x.filter (G.edge i)).filter (heavy G A)) (flip f j) = 0 := by
      have h : sum ((x.filter (G.edge i)).filter (heavy G A)) (flip f j) =
          sum ((x.filter (G.edge i)).filter (heavy G A)) (fun _ => 0) := by
        apply eq; intro w hw
        obtain ⟨p,q⟩ := List.mem_filter.mp hw
        exact z w (List.mem_filter.mpr ⟨(List.mem_filter.mp p).1,q⟩) j hj
      rw [h,con,Nat.mul_zero]
    rw [zero,Nat.zero_add,List.filter_filter] at e
    unfold I outer
    rw [List.filter_filter]
    simp only [Bool.and_comm] at e ⊢
    omega
  have upper : sum C (fun j => sum I (flip f j)) ≤ I.length*t := by
    rw [exchange]
    have v : sum I (fun i => sum C (f i)) ≤ sum I (fun _ => t) := by
      apply le; intro i hi
      exact Nat.le_trans (sub List.filter_sublist (f i)) (Nat.le_of_eq (m i hi))
    rw [con] at v
    exact v
  have l : C.length=2 := r
  change t%2=0 ∨ I.length%4=0
  generalize C = D at both upper l
  match D with
  | [j,k] =>
    obtain ⟨u,w⟩ := both j (by simp)
    have v := (both k (by simp)).1
    simp only [sum,Nat.add_zero] at upper
    have h := w (by omega)
    by_cases o : t%2=0
    · exact Or.inl o
    right
    have q : I.length*t=2*sum I (flip f j) := by omega
    rw [Nat.mul_mod] at h
    rw [show t%2=1 by omega,Nat.mul_one,Nat.mod_mod] at h
    have p := congrArg (fun n => n%4) q
    change I.length*t%4=2*sum I (flip f j)%4 at p
    rw [Nat.mul_mod] at p
    have g : t%4=1 ∨ t%4=3 := by omega
    rcases g with g|g <;> rw [g] at p <;> omega
  | [] | [_] | _::_::_::_ => simp at l
end AMIG.Graph
