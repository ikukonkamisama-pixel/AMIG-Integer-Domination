import Hand
namespace AMIG.Graph
set_option maxHeartbeats 2500000

def Arithmetic (d t N : Nat) : Prop :=
  d ∣ t*N ∧ 2 ∣ d*N ∧ 2*d ∣ t^2*N

theorem degreeColumn (G : Simple) (I : V) (f : Nat → Nat) (t d : Nat)
    (bound : ∀ i ∈ I, deg G I i ≤ d)
    (low : ∀ i ∈ I, t ≤ sum (I.filter (G.edge i)) f) :
    I.length*t ≤ d*sum I f ∧
    (d*sum I f ≤ I.length*t → (sum I f*t)%2=0) := by
  have v : sum I (fun i => sum (I.filter (G.edge i)) f) ≤ d*sum I f := by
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

theorem outerArithmetic (G H : Simple) (x y A B : V) (f : Mat) (t d : Nat)
    (hd : 0<d) (ht : 0<t)
    (r : (centers H y B).length=d)
    (de : ∀ i ∈ outer G x A, deg G (outer G x A) i ≤ d)
    (m : ∀ i ∈ outer G x A, row f y i = t)
    (z : ∀ i ∈ centers G x A, ∀ j ∈ centers H y B, f i j = 0)
    (dom : Dom G H x y f (t+t)) :
    Arithmetic d t (outer G x A).length := by
  let I := outer G x A
  let C := centers H y B
  have low (j : Nat) (hj : j ∈ C) (i : Nat) (hi : i ∈ I) :
      t ≤ sum (I.filter (G.edge i)) (flip f j) := by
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
  have rows (i : Nat) (hi : i ∈ I) : sum C (f i) ≤ t :=
    Nat.le_trans (sub List.filter_sublist (f i)) (Nat.le_of_eq (m i hi))
  have len : C.length=d := r
  have reg (i : Nat) (hi : i ∈ I) : deg G I i = d := by
    have q : sum C (fun _ => t) ≤
        sum C (fun j => sum (I.filter (G.edge i)) (flip f j)) :=
      le (fun j hj => low j hj i hi)
    rw [con,len,exchange] at q
    have u : sum (I.filter (G.edge i)) (fun z => sum C (f z)) ≤
        sum (I.filter (G.edge i)) (fun _ => t) :=
      le (fun z hz => rows z (List.mem_filter.mp hz).1)
    rw [con] at u
    exact Nat.le_antisymm (de i hi) (Nat.le_of_mul_le_mul_right (Nat.le_trans q u) ht)
  have even : 2 ∣ d*I.length := by
    have q := weightedEven G I (fun _ => 1)
    have e : sum I (fun i => 1*sum (I.filter (G.edge i)) (fun _ => 1)) =
        sum I (fun _ => d) := by
      apply eq; intro i hi
      simpa [con,deg] using reg i hi
    rw [e,con,Nat.mul_comm] at q
    exact Nat.dvd_of_mod_eq_zero q
  have bound : sum C (fun j => d*sum I (flip f j)) ≤ sum C (fun _ => I.length*t) := by
    rw [mul,exchange,con,len]
    have u := le rows
    rw [con] at u
    exact Nat.mul_le_mul_left d u
  have each (j : Nat) (hj : j ∈ C) := degreeColumn G I (flip f j) t d de (low j hj)
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (show 0<C.length by omega)
  have q : I.length*t = d*sum I (flip f j) :=
    tightPoint (fun k hk => (each k hk).1) bound j hj
  have ev := (each j hj).2 (Nat.le_of_eq q.symm)
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero ev
  refine ⟨⟨sum I (flip f j),by rw [Nat.mul_comm]; exact q⟩,even,⟨u,?_⟩⟩
  change t^2*I.length=2*d*u
  rw [Nat.pow_two,Nat.mul_comm (t*t),← Nat.mul_assoc,q,Nat.mul_assoc,hu]
  ac_rfl
#print axioms outerArithmetic
end AMIG.Graph
