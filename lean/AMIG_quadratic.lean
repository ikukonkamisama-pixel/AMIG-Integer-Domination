import Std

/- AMIG_threshold, sections 15-16. All counts are natural numbers.
   Explicit hypotheses mark the boundary of the formalization. -/
namespace AMIG

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

theorem mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    tot n f ≤ tot n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem constSum (n c : Nat) : tot n (fun _ => c) = n*c := by
  induction n <;> simp_all [tot, Nat.succ_mul]

theorem plus (n : Nat) (f g : Nat → Nat) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot, ih]; omega

theorem scale (n c : Nat) (f : Nat → Nat) :
    tot n (fun i => c * f i) = c * tot n f := by
  induction n <;> simp_all [tot, Nat.mul_add]

theorem swap (n m : Nat) (f : Nat → Nat → Nat) :
    tot n (fun i => tot m (f i)) = tot m (fun j => tot n (fun i => f i j)) := by
  induction n with
  | zero => simp [tot, constSum]
  | succ n ih => simp only [tot, ih, plus]

theorem diag (n x : Nat) (f : Nat → Nat) :
    tot n (fun y => if x = y then f y else 0) = if x < n then f x else 0 := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    simp only [tot, ih]
    split <;> split <;> split <;> first | omega | (subst x; omega)

/-- Rows are S, columns are the vertices outside X (zero padding allowed).
    s0 = s - 1. No aggregate pair-count inequality is assumed. -/
theorem pairBound (u m s0 q : Nat) (A : Nat → Nat → Nat)
    (bit : ∀ i x, A i x ≤ 1)
    (common : ∀ x, x < m → ∀ y, y < m → x ≠ y →
      tot u (fun i => A i x * A i y) ≤ s0)
    (large : 8 ≤ q)
    (low : ∀ i, i < u → q ≤ 4 * tot m (A i)) :
    u*(q*q) ≤ 32*(m*(m*s0)) := by
  let D := fun i => tot m (A i)
  let col := fun x => tot u (fun i => A i x)
  let F := fun x y => tot u (fun i => A i x * A i y)
  have upper (x : Nat) (hx : x < m) : tot m (F x) ≤ m*s0 + col x := by
    have point (y : Nat) (hy : y < m) :
        F x y ≤ s0 + (if x = y then col y else 0) := by
      by_cases h : x = y
      · subst y
        simp only [if_true]
        have t : F x x ≤ col x := by
          apply mono
          intro i _
          simpa using Nat.mul_le_mul_left (A i x) (bit i x)
        omega
      · simp only [if_neg h, Nat.add_zero]
        exact common x hx y hy h
    have a := mono point
    rw [plus, constSum, diag, if_pos hx] at a
    exact a
  have g := mono upper
  rw [plus, constSum] at g
  have eq (x : Nat) : tot m (F x) = tot u (fun i => A i x * D i) := by
    unfold F
    rw [swap]
    simp only [scale, D]
  simp only [eq] at g
  rw [swap m u] at g
  have eq2 (i : Nat) : tot m (fun x => A i x * D i) = D i * D i := by
    simp only [Nat.mul_comm (A i _) (D i), scale, D]
  simp only [eq2] at g
  have ce : tot m col = tot u D := (swap u m A).symm
  rw [ce] at g
  have lo (i : Nat) (hi : i < u) : q*q + 32*D i ≤ 32*(D i * D i) := by
    have a : q ≤ 4*D i := low i hi
    have b := Nat.mul_le_mul a a
    have c := Nat.mul_le_mul_left (D i) (show 2 ≤ D i by omega)
    grind
  have v := mono lo
  rw [plus, constSum, scale, scale] at v
  omega

/-- Section 16, last implication. q = k-1, r = d+1, s0 = s-1. -/
theorem obstruction (u n r s0 q : Nat) (A : Nat → Nat → Nat)
    (bit : ∀ i x, A i x ≤ 1)
    (common : ∀ x, x < n+2 → ∀ y, y < n+2 → x ≠ y →
      tot u (fun i => A i x * A i y) ≤ s0)
    (large : 8 ≤ q) (hn : 2 ≤ n) (size : n ≤ r*u)
    (low : ∀ i, i < u → q ≤ 4 * tot (n+2) (A i)) :
    q*q ≤ 128*r*s0*n := by
  have p := pairBound u (n+2) s0 q A bit common large low
  have a := Nat.mul_le_mul_right (q*q) size
  have b := Nat.mul_le_mul_left r p
  have c := Nat.mul_le_mul (show n+2 ≤ 2*n by omega) (show n+2 ≤ 2*n by omega)
  have e := Nat.mul_le_mul_left (32*r*s0) c
  apply Nat.le_of_mul_le_mul_left (c := n) _ (by omega)
  grind

/-- Section 15. cover is twice the rectangle coverage bound after
    replacing low side lengths by n-h and m-h. -/
theorem rectMass (k n m h W Z : Nat)
    (hn : h ≤ n) (nm : n ≤ m) (small : W < k*n)
    (cover : 2*k*(n-h)*(m-h) + m*Z ≤ 2*m*W) :
    Z ≤ 4*k*h := by
  have a := Nat.mul_le_mul_left (2*m) (Nat.le_of_lt small)
  have b := Nat.mul_le_mul_left (2*k*h) nm
  have c : 2*k*n*m + 2*k*h*h =
      2*k*(n-h)*(m-h) + 2*k*h*m + 2*k*h*n := by
    have t := Nat.sub_add_cancel hn
    have v := Nat.sub_add_cancel (Nat.le_trans hn nm)
    grind
  apply Nat.le_of_mul_le_mul_left (c := m) _ (by grind)
  grind

/-- R,C count all nonminimal lines. lines counts the excess on
    unmarked lines, with up to 2*h marked lines omitted. -/
theorem compression (k n m h W Z a b R C : Nat)
    (hk : 2 ≤ k) (hn : 16*h*k ≤ n) (nm : n ≤ m)
    (small : W < k*n) (intersection : k ≤ a+b)
    (cover : 2*k*(n-h)*(m-h) + m*Z ≤ 2*m*W)
    (base : a*(n-h)+b*(m-h) ≤ W+Z)
    (lines : a*(n-h)+b*(m-h)+R+C ≤ W+Z+2*h) :
    a+b = k ∧ R+C ≤ 6*h*k := by
  have hh := Nat.mul_le_mul_left h hk
  have hn' : h ≤ n := by grind
  have z := rectMass k n m h W Z hn' nm small cover
  have ab := Nat.mul_le_mul_left b (Nat.sub_le_sub_right nm h)
  have t := Nat.sub_add_cancel hn'
  have kn : k*(n-h)+k*h=k*n := by rw [← Nat.mul_add, t]
  rw [Nat.mul_comm h k] at hh
  rw [Nat.mul_assoc, Nat.mul_comm h k] at hn
  rw [Nat.mul_assoc] at z
  have e : a+b=k := by
    apply Classical.byContradiction
    intro bad
    have v := Nat.mul_le_mul_right (n-h) (show k+1 ≤ a+b by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at v
    omega
  have v := Nat.mul_le_mul_right (n-h) (Nat.le_of_eq e.symm)
  rw [Nat.add_mul] at v
  rw [Nat.mul_assoc, Nat.mul_comm h k]
  exact ⟨e, by omega⟩

/-- If the normalized column term and cell term fit inside unit slack,
    clear denominators to bound the special row. L/D denotes lambda. -/
theorem rowCap (f L D : Nat) (pos : 0 < D) (le : L ≤ D)
    (budget : L*f + (D-L)*f ≤ D+L) : f ≤ 2 := by
  rw [← Nat.add_mul, Nat.add_sub_of_le le] at budget
  apply Nat.le_of_mul_le_mul_left (c := D) _ pos
  omega

/-- Section 16, weight-to-degree step and pair count combined.
    weight is the full special row, zero-padded on X.
    Each row of A records neighbors outside X of one vertex of S. -/
theorem weightedObstruction (u n r s0 q : Nat) (A : Nat → Nat → Nat)
    (weight : Nat → Nat)
    (bit : ∀ i x, A i x ≤ 1)
    (common : ∀ x, x < n+2 → ∀ y, y < n+2 → x ≠ y →
      tot u (fun i => A i x * A i y) ≤ s0)
    (hr : 3 ≤ r) (large : 16*(r-1) ≤ q) (hn : 2 ≤ n) (size : n ≤ r*u)
    (cap : ∀ x, x < n+2 → weight x ≤ 2)
    (cover : ∀ i, i < u →
      q ≤ 2*(r-2) + tot (n+2) (fun x => A i x * weight x)) :
    q*q ≤ 128*r*s0*n := by
  apply obstruction u n r s0 q A bit common (by omega) hn size
  intro i hi
  have b : tot (n+2) (fun x => A i x * weight x) ≤
      tot (n+2) (fun x => 2 * A i x) := by
    apply mono
    intro x hx
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (cap x hx)
  rw [scale] at b
  have c := cover i hi
  omega

/-- If X has r-2 elements and at most the specified total number of
    missing incidences in B, its common neighborhood is large.
    miss i counts missing adjacencies at vertex i of B. -/
theorem commonSize (r n B : Nat) (miss : Nat → Nat)
    (hr : 3 ≤ r) (hb : n ≤ 2*B)
    (budget : r * tot B miss ≤ (r-2)*B) :
    n ≤ r * tot B (fun i => if miss i = 0 then 1 else 0) := by
  have a : tot B (fun _ => 1) ≤
      tot B (fun i => miss i + (if miss i = 0 then 1 else 0)) := by
    apply mono
    intro i _
    split <;> omega
  rw [constSum, Nat.mul_one, plus] at a
  have b := Nat.mul_le_mul_left r a
  rw [Nat.mul_add] at b
  have e : (r-2)*B + 2*B = r*B := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  omega

/-- Combined conditional certificate. The hypotheses still have to be
    constructed from the original product domination problem. -/
theorem certificate (n r s k B : Nat) (miss : Nat → Nat)
    (A : Nat → Nat → Nat) (w L D : Nat → Nat)
    (hr : 3 ≤ r) (_hs : r ≤ s) (hk : 16*(r-1)+1 ≤ k)
    (hn : 2 ≤ n) (hb : n ≤ 2*B)
    (missing : r * tot B miss ≤ (r-2)*B)
    (budget : ∀ x, x < n+2 → 0 < D x ∧ L x ≤ D x ∧
       L x*w x + (D x-L x)*w x ≤ D x+L x)
    (bit : ∀ i x, A i x ≤ 1)
    (letU : let u := tot B (fun i => if miss i = 0 then 1 else 0)
            (∀ x, x < n+2 → ∀ y, y < n+2 → x ≠ y →
              tot u (fun i => A i x * A i y) ≤ s-1) ∧
            (∀ i, i < u →
              k-1 ≤ 2*(r-2) + tot (n+2) (fun x => A i x * w x))) :
    (k-1)*(k-1) ≤ 128*r*(s-1)*n := by
  have size := commonSize r n B miss hr hb missing
  have cap : ∀ x, x < n+2 → w x ≤ 2 := by
    intro x hx
    obtain ⟨a,b,c⟩ := budget x hx
    exact rowCap _ _ _ a b c
  exact weightedObstruction _ n r (s-1) (k-1) A w bit letU.1 hr
    (by omega) hn size cap letU.2

#print axioms compression
#print axioms rowCap
#print axioms commonSize
#print axioms pairBound
#print axioms weightedObstruction
#print axioms certificate
end AMIG

namespace AMIG.Graph
set_option maxHeartbeats 1000000

abbrev V := List Nat
abbrev Mat := Nat → Nat → Nat
def sum : V → (Nat → Nat) → Nat
| [], _ => 0
| x::l, f => f x + sum l f

theorem add (l : V) (f g : Nat → Nat) :
    sum l (fun i => f i + g i) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sum, ih]; omega

theorem mul (l : V) (a : Nat) (f : Nat → Nat) :
    sum l (fun i => a * f i) = a * sum l f := by
  induction l <;> simp_all [sum, Nat.mul_add]

theorem con (l : V) (a : Nat) : sum l (fun _ => a) = l.length*a := by
  induction l <;> simp_all [sum, Nat.succ_mul, Nat.add_comm]

theorem le {l : V} {f g : Nat → Nat} (p : ∀ x ∈ l, f x ≤ g x) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.add_le_add (p x (by simp)) (ih fun i hi => p i (by simp [hi]))

theorem eq {l : V} {f g : Nat → Nat} (p : ∀ x ∈ l, f x = g x) :
    sum l f = sum l g :=
  Nat.le_antisymm (le fun i hi => Nat.le_of_eq (p i hi)) (le fun i hi => Nat.le_of_eq (p i hi).symm)

theorem exchange (x y : V) (f : Mat) :
    sum x (fun i => sum y (f i)) = sum y (fun j => sum x (fun i => f i j)) := by
  induction x with
  | nil => simp [sum, con]
  | cons i l ih => simp only [sum, ih, add]

theorem sub {x y : V} (p : x.Sublist y) (f : Nat → Nat) : sum x f ≤ sum y f := by
  induction p with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [sum]; omega
  | cons₂ _ _ ih => simp only [sum]; omega

theorem part (l : V) (p : Nat → Bool) (f : Nat → Nat) :
    sum l f = sum (l.filter p) f + sum (l.filter (fun i => !p i)) f := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : p i <;> simp [sum, h] <;> omega

theorem plen (l : V) (p : Nat → Bool) :
    l.length = (l.filter p).length + (l.filter (fun i => !p i)).length := by
  simpa only [con, Nat.mul_one] using part l p (fun _ => 1)

structure Simple where
  edge : Nat → Nat → Bool
  sym : ∀ i j, edge i j = edge j i
  loop : ∀ i, edge i i = false

def free (G : Simple) (r s : Nat) (x y : V) :=
  ∀ a b : V, a.Sublist x → b.Sublist y → a.length = r →
    (∀ i ∈ a, ∀ j ∈ b, G.edge i j = true) → b.length < s

def deg (G : Simple) (y : V) (i : Nat) := (y.filter (G.edge i)).length

theorem cross (G : Simple) (x y : V) (f : Nat → Nat) :
    sum x (fun i => sum (y.filter (G.edge i)) f) =
      sum y (fun j => f j * deg G x j) := by
  have aux (p : Nat → Bool) (l : V) (g : Nat → Nat) :
      sum (l.filter p) g = sum l (fun j => if p j then g j else 0) := by
    induction l with
    | nil => rfl
    | cons j l ih => cases h : p j <;> simp [h,sum,ih]
  simp only [aux]
  rw [exchange]
  apply eq
  intro j _
  unfold deg
  rw [Nat.mul_comm, ← con, aux]
  apply eq
  intro i _
  rw [G.sym i j]

theorem edgesSplit (G : Simple) (x y : V) (p : Nat → Bool) :
    sum x (deg G y) = sum x (deg G (y.filter p)) +
      sum x (deg G (y.filter (fun i => !p i))) := by
  have t (l : V) : sum x (deg G l) = sum l (deg G x) := by
    simpa [con,deg] using cross G x l (fun _ => 1)
  rw [t, t (y.filter p), t (y.filter (fun i => !p i)), part y p]

/-- A weaker explicit onset than the paper, with the same order in k. -/
theorem edgeBound (G : Simple) (s h : Nat) (x y : V) (r : Nat)
    (len : x.length ≤ h) (ban : free G r s x y) :
    sum x (deg G y) ≤ r*y.length + 2^x.length*(h*s) := by
  induction x generalizing y r with
  | nil => simp [sum]
  | cons i l ih =>
    cases r with
    | zero =>
      have sy := ban [] y (by simp) (.refl _) rfl (by simp)
      have e : sum (i::l) (deg G y) ≤ sum (i::l) (fun _ => s) :=
        le fun j _ => Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_lt sy)
      rw [con] at e
      have b := Nat.mul_le_mul_right s len
      have t := Nat.mul_le_mul_right (h*s) (show 1 ≤ 2^(i::l).length from Nat.pow_pos (by decide))
      omega
    | succ r =>
      have hl : l.length ≤ h := by simp at len; omega
      have left : free G r s l (y.filter (G.edge i)) := by
        intro a b ha hb n p
        apply ban (i::a) b (ha.cons₂ _) (hb.trans List.filter_sublist) (by simp [n])
        intro v hv j hj
        rcases List.mem_cons.mp hv with e|e
        · subst v; exact (List.mem_filter.mp (hb.subset hj)).2
        · exact p v e j hj
      have right : free G (r+1) s l (y.filter (fun j => !G.edge i j)) :=
        fun a b ha hb => ban a b (ha.cons _) (hb.trans List.filter_sublist)
      have a := ih _ _ hl left
      have b := ih _ _ hl right
      rw [sum, edgesSplit G l y (G.edge i), List.length_cons, Nat.pow_succ]
      unfold deg at *
      have t := plen y (G.edge i)
      rw [t, Nat.mul_add, Nat.succ_mul, Nat.mul_comm (2^l.length) 2, Nat.mul_assoc 2]
      omega

def high (G : Simple) (x : V) (i : Nat) := decide (x.length < 8*deg G x i)
def low (G : Simple) (x : V) := x.filter (fun i => !high G x i)

theorem few (G : Simple) (x : V) (r s h : Nat)
    (hr : 2 ≤ r) (he : h = 16*r) (hn : 2^h*(h*s) ≤ x.length)
    (ban : free G r s x x) : (x.filter (high G x)).length < h := by
  apply Classical.byContradiction
  intro hn'
  let l := (x.filter (high G x)).take h
  have len : l.length = h := by simp only [l,List.length_take]; omega
  have big : sum l (fun _ => x.length) ≤ sum l (fun i => 8*deg G x i) := by
    apply le
    intro i hi
    have t := (List.mem_filter.mp ((List.take_sublist h _).subset hi)).2
    exact Nat.le_of_lt (of_decide_eq_true t)
  rw [con, mul, len] at big
  have p : l.Sublist x := (List.take_sublist h _).trans List.filter_sublist
  have b := edgeBound G s h l x r (Nat.le_of_eq len)
    (fun a b ha => ban a b (ha.trans p))
  rw [len] at b
  rw [he, Nat.mul_assoc] at big
  have z := Nat.mul_le_mul_right x.length hr
  have pos : 0 < x.length := by
    have u := List.length_filter_le (high G x) x
    omega
  omega

def flip (f : Mat) : Mat := fun j i => f i j
def mass (x y : V) (f : Mat) := sum x (fun i => sum y (f i))
theorem turn (x y : V) (f : Mat) : mass x y f = mass y x (flip f) :=
  exchange x y f

theorem overlap (x y : V) (p q : Nat → Bool) (f : Mat) :
    mass (x.filter p) y f + mass x (y.filter q) f ≤
      mass x y f + mass (x.filter p) (y.filter q) f := by
  unfold mass
  rw [part x p (fun i => sum y (f i)), part x p (fun i => sum (y.filter q) (f i))]
  have h : sum (x.filter (fun i => !p i)) (fun i => sum (y.filter q) (f i)) ≤
      sum (x.filter (fun i => !p i)) (fun i => sum y (f i)) :=
    le fun i _ => sub List.filter_sublist _
  omega

def horiz (H : Simple) (y : V) (f : Mat) (i j : Nat) :=
  sum (y.filter (H.edge j)) (f i)

theorem side (H : Simple) (y I : V) (f : Mat) (m : Nat) (hm : y.length ≤ m) :
    8*mass I (low H y) (horiz H y f) + 7*m*mass I (low H y) f ≤
    8*m*mass I y f := by
  unfold mass
  rw [← mul, ← mul, ← mul, ← add]
  apply le
  intro i _
  unfold horiz
  rw [cross, ← mul, ← mul, ← mul, part y (high H y) (fun j => 8*(f i j * deg H (low H y) j)),
      part y (high H y) (fun j => 8*m*f i j)]
  unfold low
  rw [Nat.add_assoc, ← add]
  apply Nat.add_le_add
  · apply le
    intro j _
    have h : deg H (low H y) j ≤ m :=
      Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filter_le _ _) hm)
    have t := Nat.mul_le_mul_left (8*f i j) h
    unfold low at *
    grind
  · apply le
    intro j hj
    have t := (List.mem_filter.mp hj).2
    simp [high] at t
    have z : deg H (low H y) j ≤ deg H y j := by
      unfold deg
      exact (List.Sublist.filter _ List.filter_sublist).length_le
    have u := Nat.mul_le_mul_left (f i j) (show 8*deg H (low H y) j ≤ m by omega)
    unfold low at *
    grind

/-- Integer k-domination on the Cartesian product of the indicated graphs. -/
def Dom (G H : Simple) (x y : V) (f : Mat) (k : Nat) :=
  ∀ i ∈ x, ∀ j ∈ y, f i j ≤ k ∧
    k ≤ f i j + horiz H y f i j + horiz G x (flip f) j i

theorem rectangle (G H : Simple) (x y : V) (f : Mat) (k h : Nat)
    (dom : Dom G H x y f k) (nm : x.length ≤ y.length) (hm : 4 ≤ y.length)
    (hx : (x.filter (high G x)).length < h)
    (hy : (y.filter (high H y)).length < h) :
    2*k*(x.length-h)*(y.length-h)+y.length*mass (low G x) (low H y) f ≤
      2*y.length*mass x y f := by
  let I := low G x
  let J := low H y
  let M := horiz H y f
  let N := horiz G x (flip f)
  have a : mass I J (fun _ _ => k) ≤
      mass I J (fun i j => f i j + M i j + N j i) := by
    apply le
    intro i hi
    apply le
    intro j hj
    exact (dom i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1).2
  simp only [mass, con, add] at a
  change I.length*(J.length*k) ≤ mass I J f + mass I J M + mass I J (flip N) at a
  rw [turn I J (flip N)] at a
  change I.length*(J.length*k) ≤ mass I J f + mass I J M + mass J I N at a
  have b := side H y I f y.length (Nat.le_refl _)
  have c := side G x J (flip f) y.length nm
  change 8*mass I J M + 7*y.length*mass I J f ≤ 8*y.length*mass I y f at b
  rw [← turn I J f, ← turn x J f] at c
  change 8*mass J I N + 7*y.length*mass I J f ≤ 8*y.length*mass x J f at c
  have o : mass I y f + mass x J f ≤ mass x y f + mass I J f :=
    overlap x y _ _ f
  have px : x.length-h ≤ I.length := by
    have t := plen x (high G x)
    unfold I low
    omega
  have py : y.length-h ≤ J.length := by
    have t := plen y (high H y)
    unfold J low
    omega
  have d := Nat.mul_le_mul_right k (Nat.mul_le_mul px py)
  have e := Nat.mul_le_mul_left (8*y.length) o
  have z := Nat.mul_le_mul_right (mass I J f) hm
  change 2*k*(x.length-h)*(y.length-h)+y.length*mass I J f ≤ _
  grind

def minimum (x : V) (g : Nat → Nat) (a : Nat) :=
  (∀ i ∈ x, a ≤ g i) ∧ ∃ i ∈ x, g i = a

theorem attain (x : V) (g : Nat → Nat) (pos : 0 < x.length) :
    ∃ a, minimum x g a := by
  induction x with
  | nil => simp at pos
  | cons i l ih =>
    by_cases p : 0 < l.length
    · obtain ⟨a,h,j,hj,e⟩ := ih p
      by_cases b : g i ≤ a
      · exact ⟨g i, fun v hv => by
          rcases List.mem_cons.mp hv with rfl|t
          · exact Nat.le_refl _
          · exact Nat.le_trans b (h v t), i, by simp, rfl⟩
      · exact ⟨a, fun v hv => by
          rcases List.mem_cons.mp hv with rfl|t
          · omega
          · exact h v t, j, by simp [hj], e⟩
    · have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      exact ⟨g i, by simp [minimum]⟩

def above (x : V) (g : Nat → Nat) (a : Nat) := (x.filter (fun i => decide (a < g i))).length

theorem excess (x : V) (g : Nat → Nat) (a : Nat) (b : ∀ i ∈ x, a ≤ g i) :
    a*x.length + above x g a ≤ sum x g := by
  unfold above
  induction x with
  | nil => simp [sum]
  | cons i l ih =>
    have t := ih fun j hj => b j (by simp [hj])
    have v := b i (by simp)
    by_cases e : a < g i <;> simp [e, Nat.mul_succ, sum] <;> omega

theorem line (G : Simple) (x : V) (g : Nat → Nat) (a h : Nat)
    (b : ∀ i ∈ x, a ≤ g i) (p : (x.filter (high G x)).length < h) :
    a*(x.length-h) ≤ sum (low G x) g ∧
    a*(x.length-h) + above x g a ≤ sum (low G x) g + h := by
  have t := plen x (high G x)
  have v := excess (low G x) g a (fun i hi => b _ (List.mem_filter.mp hi).1)
  have w := Nat.mul_le_mul_left a (show x.length-h ≤ (low G x).length by unfold low; omega)
  have e : above x g a ≤ (x.filter (high G x)).length + above (low G x) g a := by
    have id (l : V) : above l g a = sum l (fun i => if a < g i then 1 else 0) := by
      unfold above
      induction l with
      | nil => rfl
      | cons i l ih => by_cases u : a < g i <;> simp [u, sum, ih, Nat.add_comm]
    have v' : above (x.filter (high G x)) g a ≤ (x.filter (high G x)).length :=
      List.length_filter_le _ _
    rw [id] at v'
    rw [id, id, part x (high G x)]
    exact Nat.add_le_add v' (Nat.le_refl _)
  omega

def row (f : Mat) (y : V) (i : Nat) := sum y (f i)

theorem inter (G H : Simple) (x y : V) (f : Mat) (k a b : Nat)
    (dom : Dom G H x y f k) (ma : minimum x (row f y) a)
    (mb : minimum y (row (flip f) x) b) : k ≤ a+b := by
  obtain ⟨i,hi,ei⟩ := ma.2
  obtain ⟨j,hj,ej⟩ := mb.2
  have t := (dom i hi j hj).2
  have v := sub (show (x.filter (G.edge i)).Sublist x from List.filter_sublist) (flip f j)
  have u : f i j + horiz H y f i j ≤ row f y i := by
    have z : ∀ l : V, j ∈ l → f i j + sum (l.filter (H.edge j)) (f i) ≤ sum l (f i) := by
      intro l
      induction l with
      | nil => simp
      | cons v l ih =>
        intro h
        rcases List.mem_cons.mp h with e|e
        · subst v
          simp only [List.filter_cons, H.loop, Bool.false_eq_true, ↓reduceIte, sum]
          exact Nat.add_le_add (Nat.le_refl _) (sub List.filter_sublist _)
        · have r := ih e
          cases g : H.edge j v <;> simp [g,sum] <;> omega
    exact z y hj
  unfold row horiz at *
  omega

def onset (r s k : Nat) := max (16*(16*r)*k) (2^(16*r)*((16*r)*s))

theorem compressGraph (G H : Simple) (x y : V) (f : Mat) (k r s : Nat)
    (hr : 2 ≤ r) (hk : 2 ≤ k) (nm : x.length ≤ y.length)
    (big : onset r s k ≤ x.length)
    (gx : free G r s x x) (hy : free H r s y y)
    (dom : Dom G H x y f k) (small : mass x y f < k*x.length) :
    ∃ a b, minimum x (row f y) a ∧ minimum y (row (flip f) x) b ∧
      a+b=k ∧ above x (row f y) a + above y (row (flip f) x) b ≤ 6*(16*r)*k ∧
      b*(y.length-x.length) ≤ 5*(16*r)*k := by
  let h := 16*r
  have hn : 16*h*k ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) big
  have hs : 2^h*(h*s) ≤ x.length := Nat.le_trans (Nat.le_max_right _ _) big
  have t := Nat.mul_le_mul_left (16*h) hk
  have hx := few G x r s h hr rfl hs gx
  have hy' := few H y r s h hr rfl (Nat.le_trans hs nm) hy
  have hp : 32 ≤ h := by unfold h; omega
  have c := rectangle G H x y f k h dom nm (by omega) hx hy'
  obtain ⟨a,ma⟩ := attain x (row f y) (by omega)
  obtain ⟨b,mb⟩ := attain y (row (flip f) x) (by omega)
  have i := inter G H x y f k a b dom ma mb
  have u := line G x (row f y) a h ma.1 hx
  have v := line H y (row (flip f) x) b h mb.1 hy'
  have o : sum (low G x) (row f y) + sum (low H y) (row (flip f) x) ≤
      mass x y f + mass (low G x) (low H y) f := by
    change mass (low G x) y f + mass (low H y) x (flip f) ≤ _
    rw [← turn x (low H y) f]
    exact overlap x y _ _ f
  have base := Nat.le_trans (Nat.add_le_add u.1 v.1) o
  have d := compression k x.length y.length h (mass x y f) (mass (low G x) (low H y) f)
    a b (above x (row f y) a) (above y (row (flip f) x) b) hk hn nm small i c base (by omega)
  refine ⟨a,b,ma,mb,d.1,d.2,?_⟩
  have z := rectMass k x.length y.length h _ _ (by omega) nm small c
  have e : a*(x.length-h)+b*(y.length-h)+k*h =
      k*x.length+b*(y.length-x.length) := by
    rw [← d.1, Nat.add_mul, Nat.add_mul]
    have e₁ := Nat.sub_add_cancel (show h ≤ x.length by omega)
    have e₂ := Nat.sub_add_cancel (show h ≤ y.length by omega)
    have e₃ := Nat.sub_add_cancel nm
    grind
  change b*(y.length-x.length) ≤ 5*h*k
  rw [Nat.mul_assoc, Nat.mul_comm h k]
  rw [Nat.mul_assoc] at z
  omega

theorem saturationLower (G H : Simple) (x y : V) (f : Mat) (k r s : Nat)
    (hr : 2 ≤ r) (hk : 2 ≤ k) (big : onset r s k ≤ x.length)
    (gap : x.length+5*(16*r)*k < y.length)
    (gx : free G r s x x) (hy : free H r s y y)
    (dom : Dom G H x y f k) : k*x.length ≤ mass x y f := by
  apply Classical.byContradiction
  intro bad
  have small : mass x y f < k*x.length := by omega
  obtain ⟨a,b,ma,_,e,_,u⟩ := compressGraph G H x y f k r s hr hk (by omega) big gx hy dom small
  have t := excess x _ a ma.1
  change a*x.length + _ ≤ mass x y f at t
  have p : 1 ≤ b := by
    by_cases z : b = 0
    · have w : a=k := by omega
      rw [w] at t
      omega
    · omega
  have w := Nat.mul_le_mul_right (y.length-x.length) p
  omega

def star : Simple where
  edge i j := decide ((i=0 ∧ j≠0) ∨ (j=0 ∧ i≠0))
  sym i j := by simp [or_comm]
  loop i := by simp

theorem noncenter (x : V) (nd : x.Nodup) (big : 2 ≤ x.length) :
    ∃ j ∈ x, j ≠ 0 := by
  cases x with
  | nil => simp at big
  | cons i l =>
    by_cases p : i=0
    · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil l (by intro e; simp [e] at big)
      exact ⟨j,by simp [hj],fun e => (List.nodup_cons.mp nd).1 (by rw [p, ← e]; exact hj)⟩
    · exact ⟨i,by simp,p⟩

theorem starFree (n r s : Nat) (hr : 2 ≤ r) (hs : r ≤ s) :
    free star r s (List.range n) (List.range n) := by
  intro a b ha hb len p
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,hi,u⟩ := noncenter a (List.nodup_range.sublist ha) (by omega)
  obtain ⟨j,hj,v⟩ := noncenter b (List.nodup_range.sublist hb) (by omega)
  have z := p i hi j hj
  simp [star,u,v] at z

def witness (k : Nat) : Mat := fun _ j => if j=0 then k else 0

theorem center (l : V) (k : Nat) (nd : l.Nodup) :
    sum l (fun j => if j=0 then k else 0) = if 0 ∈ l then k else 0 := by
  induction l with
  | nil => simp [sum]
  | cons j l ih =>
    obtain ⟨h,d⟩ := List.nodup_cons.mp nd
    by_cases p : j=0
    · subst j; simp [sum,ih d,h]
    · simp [sum,ih d,p,Ne.symm p]

theorem witnessDom (n m k : Nat) (hm : 0 < m) :
    Dom star star (List.range n) (List.range m) (witness k) k := by
  intro i _ j _
  constructor
  · unfold witness; split <;> omega
  · by_cases p : j=0
    · simp only [witness, if_pos p]
      omega
    · have q : horiz star (List.range m) (witness k) i j = k := by
        unfold horiz witness
        rw [center _ k (List.nodup_range.sublist List.filter_sublist)]
        simp [star, p, hm]
      omega

/-- Exact minimum defined by lower bound plus attainment, without an Inf convention. -/
def IsMinimum (n m r s k W : Nat) :=
  (∀ G H : Simple, ∀ f : Mat,
    free G r s (List.range n) (List.range n) →
    free H r s (List.range m) (List.range m) →
    Dom G H (List.range n) (List.range m) f k →
    W ≤ mass (List.range n) (List.range m) f) ∧
  (∃ G H : Simple, ∃ f : Mat,
    free G r s (List.range n) (List.range n) ∧
    free H r s (List.range m) (List.range m) ∧
    Dom G H (List.range n) (List.range m) f k ∧
    mass (List.range n) (List.range m) f = W)

theorem saturation (n m r s k : Nat) (hr : 2 ≤ r) (hs : r ≤ s) (hk : 2 ≤ k)
    (big : onset r s k ≤ n) (gap : n+5*(16*r)*k < m) :
    IsMinimum n m r s k (k*n) := by
  have hm : 0 < m := by omega
  constructor
  · intro G H f gx hy d
    simpa only [List.length_range] using saturationLower G H (List.range n) (List.range m)
      f k r s hr hk (by simpa using big) (by simpa using gap) gx hy d
  · refine ⟨star,star,witness k,starFree n r s hr hs,starFree m r s hr hs,witnessDom n m k hm,?_⟩
    unfold mass witness
    simp only [center _ k List.nodup_range, List.mem_range, if_pos hm, con, List.length_range]
    exact Nat.mul_comm _ _

#print axioms compressGraph
#print axioms saturation
end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 1000000

theorem density (G : Simple) (s h : Nat) (x y : V) (d : Nat)
    (len : x.length ≤ h) (ban : free G (d+1) s x y) :
    sum x (deg G y) ≤ d*y.length + 2^x.length*(h*s) := by
  induction x generalizing y d with
  | nil => simp [sum]
  | cons i l ih =>
    cases d with
    | zero =>
      have e : sum (i::l) (deg G y) ≤ sum (i::l) (fun _ => s) := by
        apply le
        intro j hj
        have u : [j].Sublist (i::l) := List.singleton_sublist.mpr hj
        exact Nat.le_of_lt (ban [j] (y.filter (G.edge j)) u List.filter_sublist rfl
          (by intro v hv z hz; simp at hv; subst v; exact (List.mem_filter.mp hz).2))
      rw [con] at e
      have b := Nat.mul_le_mul_right s len
      have t := Nat.mul_le_mul_right (h*s) (show 1 ≤ 2^(i::l).length from Nat.pow_pos (by decide))
      omega
    | succ d =>
      have hl : l.length ≤ h := by simp at len; omega
      have left : free G (d+1) s l (y.filter (G.edge i)) := by
        intro a b ha hb n p
        apply ban (i::a) b (ha.cons₂ _) (hb.trans List.filter_sublist) (by simp [n])
        intro v hv j hj
        rcases List.mem_cons.mp hv with e|e
        · subst v; exact (List.mem_filter.mp (hb.subset hj)).2
        · exact p v e j hj
      have right : free G (d+1+1) s l (y.filter (fun j => !G.edge i j)) :=
        fun a b ha hb => ban a b (ha.cons _) (hb.trans List.filter_sublist)
      have a := ih _ _ hl left
      have b := ih _ _ hl right
      rw [sum, edgesSplit G l y (G.edge i), List.length_cons, Nat.pow_succ]
      unfold deg at *
      have t := plen y (G.edge i)
      rw [t, Nat.mul_add, Nat.succ_mul, Nat.mul_comm (2^l.length) 2, Nat.mul_assoc 2]
      omega

def wt (n u : Nat) := min n (2*(n-u))
theorem scalar (n m u v : Nat) (a : u ≤ n) (b : v ≤ m) :
    wt n u*v + wt m v*u ≤ n*m := by
  unfold wt
  by_cases p : 2*u ≤ n
  · rw [Nat.min_eq_left (by omega : n ≤ 2*(n-u))]
    have e := Nat.mul_le_mul_right (m-v) p
    have z := Nat.mul_le_mul_right u (Nat.min_le_right m (2*(m-v)))
    have t := Nat.sub_add_cancel b
    have w := congrArg (fun x => n*x) t; dsimp at w
    grind
  · rw [Nat.min_eq_right (by omega : 2*(n-u) ≤ n)]
    by_cases q : 2*v ≤ m
    · rw [Nat.min_eq_left (by omega : m ≤ 2*(m-v))]
      have e := Nat.mul_le_mul_right (n-u) q
      have t := Nat.sub_add_cancel a
      have w := congrArg (fun x => m*x) t; dsimp at w
      grind
    · rw [Nat.min_eq_right (by omega : 2*(m-v) ≤ m)]
      have t := Nat.sub_add_cancel a
      have t' := Nat.sub_add_cancel b
      have z := Nat.sub_add_cancel (by omega : n ≤ 2*u)
      have z' := Nat.sub_add_cancel (by omega : m ≤ 2*v)
      have g : 0 ≤ (2*u-n)*(2*v-m) := Nat.zero_le _
      have w := congrArg (fun x => v*x) t
      have w2 := congrArg (fun x => u*x) t'
      have w3 := congrArg (fun x => x*(2*v-m)) z
      have w4 := congrArg (fun x => n*x) z'
      have w5 := congrArg (fun x => u*x) z'
      dsimp at w w2 w3 w4 w5
      grind

def errTerm (d s : Nat) := 2^(16*(d+1))*((16*(d+1))*s)

def coeff (G : Simple) (y : V) (i : Nat) := wt y.length (deg G y i)
theorem coeffSum (G : Simple) (x y : V) (d s : Nat)
    (ban : free G (d+1) s x y) (big : 2*errTerm d s < y.length) :
    (x.length-d)*y.length ≤ sum x (coeff G y) := by
  let p := fun i => decide (y.length < 2*deg G y i)
  let t := x.filter p
  let z := x.filter (fun i => !p i)
  let h := 16*(d+1)
  have bound (l : V) (sl : l.Sublist t) (len : l.length ≤ h) :
      sum l (deg G y) ≤ d*y.length + errTerm d s := by
    have f : free G (d+1) s l y :=
      fun a b ha => ban a b (ha.trans (sl.trans List.filter_sublist))
    have e := density G s h l y d len f
    exact Nat.le_trans e (Nat.add_le_add_left (Nat.mul_le_mul_right (h*s)
      (Nat.pow_le_pow_right (by decide : 0 < 2) len)) _)
  have len : t.length ≤ h := by
    apply Classical.byContradiction
    intro fail
    let l := t.take h
    have sl : l.Sublist t := List.take_sublist _ _
    have n : l.length = h := by simp only [l,List.length_take]; omega
    have a := bound l sl (Nat.le_of_eq n)
    have b : sum l (fun _ => y.length) ≤ sum l (fun i => 2*deg G y i) := by
      apply le
      intro i hi
      exact Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp (sl.subset hi)).2)
    rw [con,mul,n] at b
    unfold h at b
    rw [Nat.mul_assoc,Nat.succ_mul d] at b
    omega
  have a := bound t (.refl _) len
  have b : sum t (coeff G y) + 2*sum t (deg G y) = 2*(t.length*y.length) := by
    rw [← mul, ← add, ← con]
    rw [← mul]
    apply eq
    intro i hi
    have u : y.length < 2*deg G y i := of_decide_eq_true (List.mem_filter.mp hi).2
    have v : deg G y i ≤ y.length := List.length_filter_le _ _
    unfold coeff wt
    omega
  have c : sum z (coeff G y) = z.length*y.length := by
    rw [← con]
    apply eq
    intro i hi
    have u := (List.mem_filter.mp hi).2
    simp [p] at u
    unfold coeff wt
    omega
  have line : t.length*y.length ≤ sum t (coeff G y) + d*y.length := by
    by_cases sm : t.length ≤ d
    · have e := Nat.mul_le_mul_right y.length sm
      omega
    · have e := Nat.mul_le_mul_right y.length (show d+1 ≤ t.length by omega)
      rw [Nat.succ_mul] at e
      omega
  rw [part x p, plen x p]
  change (t.length+z.length-d)*y.length ≤ sum t (coeff G y) + sum z (coeff G y)
  rw [Nat.sub_mul,Nat.add_mul]
  omega

theorem own (G : Simple) (x : V) (i : Nat) (hi : i ∈ x) (f : Nat → Nat) :
    f i + sum (x.filter (G.edge i)) f ≤ sum x f := by
  induction x with
  | nil => simp at hi
  | cons v l ih =>
    rcases List.mem_cons.mp hi with e|e
    · subst v
      simp only [List.filter_cons, G.loop, Bool.false_eq_true, ↓reduceIte, sum]
      exact Nat.add_le_add (Nat.le_refl _) (sub List.filter_sublist _)
    · have r := ih e
      cases g : G.edge i v <;> simp [g,sum] <;> omega

def charge (G H : Simple) (A B : V) (f : Mat) (i j : Nat) :=
  coeff G A i * (f i j * deg H B j)

theorem chargeBound (G H : Simple) (x y A B : V) (f : Mat) (a b d : Nat)
    (bs : B.Sublist y) (ca : (x.length-d)*A.length ≤ sum x (coeff G A))
    (dom : Dom G H x y f (a+b))
    (mb : ∀ j ∈ B, row (flip f) x j = b) :
    (A.length*B.length)*(a*(x.length-d)) ≤ mass x y (charge G H A B f) := by
  have p (i : Nat) (hi : i ∈ x) : B.length*a ≤ sum y (fun j => f i j * deg H B j) := by
    rw [← cross, ← con]
    apply le
    intro j hj
    have e := mb j hj
    have z := (dom i hi j (bs.subset hj)).2
    have t := own G x i hi (flip f j)
    unfold row horiz flip at *
    omega
  have e := Nat.mul_le_mul_left (B.length*a) ca
  rw [← mul] at e
  have u : A.length*B.length*(a*(x.length-d)) = B.length*a*((x.length-d)*A.length) := by grind
  rw [u]
  apply Nat.le_trans e
  apply le
  intro i hi
  unfold charge
  rw [mul,Nat.mul_comm (B.length*a)]
  exact Nat.mul_le_mul_left _ (p i hi)

theorem duality (G H : Simple) (x y A B : V) (f : Mat) (a b d : Nat)
    (asub : A.Sublist x) (bs : B.Sublist y)
    (ca : (x.length-d)*A.length ≤ sum x (coeff G A))
    (cb : (y.length-d)*B.length ≤ sum y (coeff H B))
    (pos : 0 < A.length*B.length)
    (dom : Dom G H x y f (a+b))
    (ma : ∀ i ∈ A, row f y i = a) (mb : ∀ j ∈ B, row (flip f) x j = b) :
    a*(x.length-d)+b*(y.length-d) ≤ mass x y f := by
  have tr : Dom H G y x (flip f) (b+a) := by
    intro j hj i hi
    have z := dom i hi j hj
    change f i j ≤ b+a ∧ b+a ≤ f i j + horiz G x (flip f) j i + horiz H y f i j
    omega
  have u := chargeBound G H x y A B f a b d bs ca dom mb
  have v := chargeBound H G y x B A (flip f) b a d asub cb tr ma
  rw [Nat.mul_comm B.length, turn] at v
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add u v)
  unfold mass
  rw [← add, ← mul]
  apply le
  intro i _
  rw [← add, ← mul]
  apply le
  intro j _
  have z := scalar A.length B.length (deg G A i) (deg H B j)
    (List.length_filter_le _ _) (List.length_filter_le _ _)
  have t := Nat.mul_le_mul_right (f i j) z
  unfold charge flip coeff
  grind

def threshold (r s k : Nat) := max (onset r s k) (4*errTerm (r-1) s+2)

theorem weighted (G H : Simple) (x y : V) (f : Mat) (k d s : Nat)
    (hr : 2 ≤ d+1) (hk : 2 ≤ k) (nm : x.length ≤ y.length)
    (big : threshold (d+1) s k ≤ x.length)
    (gx : free G (d+1) s x x) (hy : free H (d+1) s y y)
    (dom : Dom G H x y f k) (small : mass x y f < k*x.length) :
    ∃ a b, minimum x (row f y) a ∧ minimum y (row (flip f) x) b ∧
      a+b=k ∧ 1 ≤ b ∧ a*(x.length-d)+b*(y.length-d) ≤ mass x y f := by
  have big1 : onset (d+1) s k ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) big
  have big2 : 4*errTerm d s+2 ≤ x.length := Nat.le_trans (Nat.le_max_right _ _) big
  have t : 16*(16*(d+1))*k ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) big1
  obtain ⟨a,b,ma,mb,e,ex,_⟩ := compressGraph G H x y f k (d+1) s hr hk nm big1 gx hy dom small
  have bp : 1 ≤ b := by
    have l := excess x _ a ma.1
    change a*x.length + _ ≤ mass x y f at l
    by_cases p : b=0
    · rw [show a=k by omega] at l
      omega
    · omega
  refine ⟨a,b,ma,mb,e,bp,?_⟩
  let A := x.filter (fun i => !decide (a < row f y i))
  let B := y.filter (fun j => !decide (b < row (flip f) x j))
  have pa : x.length = above x (row f y) a + A.length := plen _ _
  have pb : y.length = above y (row (flip f) x) b + B.length := plen _ _
  rw [Nat.mul_assoc 16 (16*(d+1))] at t
  rw [Nat.mul_assoc 6 (16*(d+1))] at ex
  have la : 2*errTerm d s < A.length := by omega
  have lb : 2*errTerm d s < B.length := by omega
  have ga : free G (d+1) s x A := fun p q u v => gx p q u (v.trans List.filter_sublist)
  have gb : free H (d+1) s y B := fun p q u v => hy p q u (v.trans List.filter_sublist)
  rw [← e] at dom
  apply duality G H x y A B f a b d List.filter_sublist List.filter_sublist
    (coeffSum G x A d s ga la) (coeffSum H y B d s gb lb)
    (Nat.mul_pos (by omega) (by omega)) dom
  · intro i hi
    obtain ⟨u,v⟩ := List.mem_filter.mp hi
    have w := ma.1 i u
    simp at v
    omega
  · intro j hj
    obtain ⟨u,v⟩ := List.mem_filter.mp hj
    have w := mb.1 j u
    simp at v
    omega

theorem lower (G H : Simple) (x y : V) (f : Mat) (k r s : Nat)
    (hr : 2 ≤ r) (hk : 2 ≤ k) (nm : x.length ≤ y.length)
    (big : threshold r s k ≤ x.length)
    (gx : free G r s x x) (hy : free H r s y y)
    (dom : Dom G H x y f k) :
    min (k*x.length) (k*(x.length-(r-1))+(y.length-x.length)) ≤ mass x y f := by
  by_cases w : k*x.length ≤ mass x y f
  · exact Nat.le_trans (Nat.min_le_left _ _) w
  cases r with
  | zero => omega
  | succ d =>
    obtain ⟨a,b,_,_,e,p,v⟩ := weighted G H x y f k d s hr hk nm big gx hy dom (by omega)
    have l : 16*(16*(d+1))*k ≤ x.length :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
    have u := Nat.mul_le_mul_left (16*(16*(d+1))) hk
    have m : y.length-d = (x.length-d)+(y.length-x.length) := by omega
    have z := Nat.mul_le_mul_right (y.length-x.length) p
    rw [m, Nat.mul_add] at v
    rw [Nat.succ_sub_one, ← e, Nat.add_mul a b (x.length-d)]
    omega

theorem sharpSaturation (n m r s k : Nat) (hr : 2 ≤ r) (hs : r ≤ s) (hk : 2 ≤ k)
    (big : threshold r s k ≤ n) (gap : n+k*(r-1) ≤ m) :
    IsMinimum n m r s k (k*n) := by
  have l : 16*(16*r)*k ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
  have u := Nat.mul_le_mul_left (16*(16*r)) hk
  have hm : 0 < m := by omega
  constructor
  · intro G H f gx hy dom
    have b := lower G H (List.range n) (List.range m) f k r s hr hk
      (by simp; omega) (by simpa using big) gx hy dom
    simp only [List.length_range] at b
    have z : k*(n-(r-1))+k*(r-1)=k*n := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : r-1 ≤ n)]
    omega
  · refine ⟨star,star,witness k,starFree n r s hr hs,starFree m r s hr hs,witnessDom n m k hm,?_⟩
    unfold mass witness
    simp only [center _ k List.nodup_range,List.mem_range,if_pos hm,con,List.length_range]
    exact Nat.mul_comm _ _

#print axioms weighted
#print axioms lower
#print axioms sharpSaturation
end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 2000000

def rim (n i j : Nat) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i=1 ∧ j+1=n) ∨ (j=1 ∧ i+1=n)

instance (n i j : Nat) : Decidable (rim n i j) := by unfold rim; infer_instance

def wheel (n : Nat) : Simple where
  edge i j := decide (i ≠ j ∧ (i=0 ∨ j=0 ∨ rim n i j))
  sym i j := by
    have t : (i ≠ j ∧ (i=0 ∨ j=0 ∨ rim n i j)) ↔ (j ≠ i ∧ (j=0 ∨ i=0 ∨ rim n j i)) := by unfold rim; omega
    simp only [t]
  loop i := by simp

theorem noThree {n i v w z : Nat} (vi : v<n) (wi : w<n) (zi : z<n) (_hi : i ≠ 0) (_hin : i<n) (hn : 6≤n)
    (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z)
    (a : rim n i v) (b : rim n i w) (c : rim n i z) : False := by
  unfold rim at *
  by_cases p : i = 1
  · omega
  by_cases q : i+1=n
  · omega
  omega

theorem noSquare {n i j v w : Nat} (_hi : i ≠ 0) (_hj : j ≠ 0)
    (hn : 6≤n) (_hv : v ≠ 0) (_hw : w ≠ 0) (ij : i ≠ j) (vw : v ≠ w)
    (a : rim n i v) (b : rim n i w) (c : rim n j v) (d : rim n j w) : False := by
  unfold rim at *
  by_cases p : i = 1
  · omega
  by_cases q : i+1=n
  · omega
  omega

theorem wheelFree (n s : Nat) (hn : 6 ≤ n) (hs : 3 ≤ s) :
    free (wheel n) 2 s (List.range n) (List.range n) := by
  intro a b ha hb len p
  apply Classical.byContradiction
  intro fail
  have da := List.nodup_range.sublist ha
  have db := List.nodup_range.sublist hb
  match a, b with
  | [i,j], v::w::z::l =>
    have ij : i ≠ j := by simp at da; exact da
    simp only [List.nodup_cons, List.mem_cons, not_or] at db
    have iv := p i (by simp) v (by simp)
    have iw := p i (by simp) w (by simp)
    have iz := p i (by simp) z (by simp)
    have jv := p j (by simp) v (by simp)
    have jw := p j (by simp) w (by simp)
    have jz := p j (by simp) z (by simp)
    simp only [wheel, decide_eq_true_eq] at iv iw iz jv jw jz
    have i₀ := List.mem_range.mp (ha.subset (show i ∈ [i,j] by simp))
    have j₀ := List.mem_range.mp (ha.subset (show j ∈ [i,j] by simp))
    have v₀ := List.mem_range.mp (hb.subset (show v ∈ v::w::z::l by simp))
    have w₀ := List.mem_range.mp (hb.subset (show w ∈ v::w::z::l by simp))
    have z₀ := List.mem_range.mp (hb.subset (show z ∈ v::w::z::l by simp))
    have vw := db.1.1
    have vz := db.1.2.1
    have wz := db.2.1.1
    by_cases e : v=0
    · have a := noSquare (n:=n) (i:=i) (j:=j) (v:=w) (w:=z)
        (by omega) (by omega) hn (by omega) (by omega) ij wz
      exact a (by grind) (by grind) (by grind) (by grind)
    by_cases f : w=0
    · have a := noSquare (n:=n) (i:=i) (j:=j) (v:=v) (w:=z)
        (by omega) (by omega) hn e (by omega) ij vz
      exact a (by grind) (by grind) (by grind) (by grind)
    by_cases g : z=0
    · have a := noSquare (n:=n) (i:=i) (j:=j) (v:=v) (w:=w)
        (by omega) (by omega) hn e f ij vw
      exact a (by grind) (by grind) (by grind) (by grind)
    by_cases u : i=0
    · exact noThree v₀ w₀ z₀ (by omega) j₀ hn e f g vw vz wz (by grind) (by grind) (by grind)
    · exact noThree v₀ w₀ z₀ u i₀ hn e f g vw vz wz (by grind) (by grind) (by grind)
  | [], _ => simp at len
  | [_], _ => simp at len
  | _::_::_::_, _ => simp at len
  | _, [] => simp at fail; omega
  | _, [_] => simp at fail; omega
  | _, [_,_] => simp at fail; omega

end AMIG.Graph
namespace AMIG.Graph

theorem oneSum (l : V) (f : Nat → Nat) (i : Nat) (hi : i ∈ l) : f i ≤ sum l f := by
  have p : [i].Sublist l := List.singleton_sublist.mpr hi
  simpa [sum] using sub p f

theorem twoSum (l : V) (f : Nat → Nat) (i j : Nat) (hi : i ∈ l) (hj : j ∈ l)
    (ne : i≠j) : f i + f j ≤ sum l f := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    rw [sum]
    rcases List.mem_cons.mp hi with e|u
    · subst x
      exact Nat.add_le_add (Nat.le_refl _) (oneSum l f j (by simpa [Ne.symm ne] using hj))
    · rcases List.mem_cons.mp hj with e|v
      · subst x; rw [Nat.add_comm (f i)]; exact Nat.add_le_add (Nat.le_refl _) (oneSum l f i u)
      · have a := ih u v; omega

def adj (n i : Nat) := (List.range n).filter ((wheel n).edge i)

theorem twoRim (n i : Nat) (hn : 6≤n) (hi : i<n) :
    ∃ u v, u ∈ adj n i ∧ v ∈ adj n i ∧ u ≠ v ∧ u ≠ 0 ∧ v ≠ 0 := by
  by_cases e : i=0
  · exact ⟨1,2, by simp [adj,wheel,e]; omega⟩
  by_cases c : i=1
  · exact ⟨2,n-1, by simp [adj,wheel,c,rim]; omega⟩
  by_cases p : i+1=n
  · exact ⟨1,i-1, by simp [adj,wheel,rim]; omega⟩
  exact ⟨i-1,i+1, by simp [adj,wheel,rim]; omega⟩

def paint (a b : Nat) : Mat :=
  fun i j => if i=0 then (if j=0 then 0 else b) else (if j=0 then a else 0)

theorem give (n a b i j : Nat) (hn : 6 ≤ n) (hj : j<n) :
    (if i=0 then 2*b else if j=0 then 0 else a) ≤
      horiz (wheel n) (List.range n) (paint a b) i j := by
  change _ ≤ sum (adj n j) (paint a b i)
  by_cases e : i=0
  · obtain ⟨v,w,hv,hw,u,t,r⟩ := twoRim n j hn hj
    have z := twoSum _ (paint a b i) v w hv hw u
    simp only [paint,if_pos e,if_neg t,if_neg r] at z ⊢
    omega
  · by_cases p : j=0
    · simp [e,p]
    have z := oneSum (adj n j) (paint a b i) 0 (by simp [adj,wheel,p]; omega)
    simpa [e,p,paint] using z

theorem transposePaint (a b : Nat) : flip (paint a b) = paint b a := by
  funext i j
  unfold flip paint
  split <;> split <;> simp_all

theorem wheelDom (n k : Nat) (hn : 6 ≤ n) (hk : 2 ≤ k) :
    Dom (wheel n) (wheel n) (List.range n) (List.range n)
      (paint (k/2) (k-k/2)) k := by
  intro i hi j hj
  have a := give n (k/2) (k-k/2) i j hn (List.mem_range.mp hj)
  have b := give n (k-k/2) (k/2) j i hn (List.mem_range.mp hi)
  rw [transposePaint]
  have e : paint (k/2) (k-k/2) i j = (if i=0 then (if j=0 then 0 else k-k/2) else (if j=0 then k/2 else 0)) := rfl
  rw [e]
  by_cases u : i=0 <;> by_cases v : j=0 <;> simp only [u,v,↓reduceIte] at a b ⊢ <;> omega

theorem nonzeroMass (n b : Nat) (hn : 0<n) :
    sum (List.range n) (fun j => if j=0 then 0 else b) = (n-1)*b := by
  have e : sum (List.range n) (fun j => (if j=0 then 0 else b) + (if j=0 then b else 0)) =
      sum (List.range n) (fun _ => b) := by
    apply eq
    intro i _
    split <;> simp
  rw [add,center _ b List.nodup_range, if_pos (List.mem_range.mpr hn),con,List.length_range] at e
  have t := Nat.succ_mul (n-1) b
  rw [show (n-1).succ=n by omega] at t
  omega

theorem cost (n a b : Nat) (hn : 0<n) :
    mass (List.range n) (List.range n) (paint a b) = (a+b)*(n-1) := by
  have t : mass (List.range n) (List.range n) (paint a b) =
      sum (List.range n) (fun i => (if i=0 then (n-1)*b else 0) + (if i=0 then 0 else a)) := by
    apply eq
    intro i _
    by_cases u : i=0
    · unfold paint; simp [u, nonzeroMass n b hn]
    · unfold paint; simp [u,center _ a List.nodup_range,hn]
  rw [t,add,center _ _ List.nodup_range,if_pos (List.mem_range.mpr hn),nonzeroMass n a hn]
  grind

theorem equalWheel (n s k : Nat) (hs : 3 ≤ s) (hk : 2 ≤ k)
    (big : threshold 2 s k ≤ n) : IsMinimum n n 2 s k (k*(n-1)) := by
  have t : 16*(16*2)*k ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
  have hn : 6 ≤ n := by omega
  constructor
  · intro G H f gx hy dom
    have v := lower G H (List.range n) (List.range n) f k 2 s (by decide) hk
      (Nat.le_refl _) (by simpa using big) gx hy dom
    simp only [List.length_range, Nat.sub_self, Nat.add_zero] at v
    have b := Nat.mul_le_mul_left k (Nat.sub_le n 1)
    exact Nat.le_trans (Nat.le_min.mpr ⟨b,Nat.le_refl _⟩) v
  · have u := wheelFree n s hn hs
    refine ⟨wheel n,wheel n,paint (k/2) (k-k/2),u,u,wheelDom n k hn hk,?_⟩
    rw [cost _ _ _ (by omega),show k/2+(k-k/2)=k by omega]

#print axioms equalWheel
end AMIG.Graph

namespace AMIG.Graph

theorem generalUpper (n m r s k : Nat) (hr : 2 ≤ r) (hs : r ≤ s) (hm : 0 < m) :
    ∃ G H : Simple, ∃ f : Mat,
    free G r s (List.range n) (List.range n) ∧
    free H r s (List.range m) (List.range m) ∧
    Dom G H (List.range n) (List.range m) f k ∧
    mass (List.range n) (List.range m) f = k*n := by
  refine ⟨star,star,witness k,starFree n r s hr hs,starFree m r s hr hs,witnessDom n m k hm,?_⟩
  unfold mass witness
  simp only [center _ k List.nodup_range,List.mem_range,if_pos hm,con,List.length_range]
  exact Nat.mul_comm _ _

theorem rectDom (n m a b : Nat) (hn : 6 ≤ n) (hm : 6 ≤ m) (ab : b ≤ 2*a) (ba : a ≤ 2*b) :
    Dom (wheel n) (wheel m) (List.range n) (List.range m) (paint a b) (a+b) := by
  intro i hi j hj
  have h := give m a b i j hm (List.mem_range.mp hj)
  have v := give n b a j i hn (List.mem_range.mp hi)
  rw [transposePaint]
  have e : paint a b i j = (if i=0 then (if j=0 then 0 else b) else (if j=0 then a else 0)) := rfl
  rw [e]
  by_cases u : i=0 <;> by_cases w : j=0 <;> simp only [u,w,↓reduceIte] at h v ⊢ <;> omega

theorem rectCost (n m a b : Nat) (hn : 0<n) (hm : 0<m) :
    mass (List.range n) (List.range m) (paint a b) = a*(n-1)+b*(m-1) := by
  have t : mass (List.range n) (List.range m) (paint a b) =
      sum (List.range n) (fun i => (if i=0 then (m-1)*b else 0) + (if i=0 then 0 else a)) := by
    apply eq
    intro i _
    by_cases u : i=0
    · unfold paint; simp [u,nonzeroMass m b hm]
    · unfold paint; simp [u,center _ a List.nodup_range,hm]
  rw [t,add,center _ _ List.nodup_range,if_pos (List.mem_range.mpr hn),nonzeroMass n a hn]
  grind

theorem smallDemand (n m s k : Nat) (hs : 3 ≤ s) (hk : 2 ≤ k) (hu : k ≤ 3)
    (nm : n ≤ m) (big : threshold 2 s k ≤ n) :
    IsMinimum n m 2 s k (min (k*n) (k*(n-1)+(m-n))) := by
  have t : 16*(16*2)*k ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
  have hn : 6 ≤ n := by omega
  constructor
  · intro G H f gx hy dom
    simpa only [List.length_range] using lower G H (List.range n) (List.range m) f k 2 s
      (by decide) hk (by simpa using nm) (by simpa using big) gx hy dom
  · by_cases p : k*n ≤ k*(n-1)+(m-n)
    · rw [Nat.min_eq_left p]
      exact generalUpper n m 2 s k (by decide) (by omega) (by omega)
    rw [Nat.min_eq_right (by omega : k*(n-1)+(m-n) ≤ k*n)]
    have h := rectDom n m (k-1) 1 hn (by omega) (by omega) (by omega)
    rw [show k-1+1=k by omega] at h
    refine ⟨wheel n,wheel m,paint (k-1) 1,wheelFree n s hn hs,wheelFree m s (by omega) hs,h,?_⟩
    rw [rectCost _ _ _ _ (by omega) (by omega),Nat.sub_mul]
    have v := Nat.mul_le_mul_right (n-1) hk
    omega

#print axioms generalUpper
#print axioms smallDemand
end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 1000000

theorem peak {l : V} {F G : Nat → Nat} {c : Nat}
    (p : ∀ i ∈ l, F i ≤ G i) (s : sum l G ≤ sum l F + c)
    (i : Nat) (hi : i ∈ l) : G i ≤ F i + c := by
  induction l with
  | nil => simp at hi
  | cons v l ih =>
    have a := p v (by simp)
    have b : ∀ x ∈ l, F x ≤ G x := fun x hx => p x (by simp [hx])
    have u := le b
    simp only [sum] at s
    rcases List.mem_cons.mp hi with e|e
    · subst v; omega
    · exact ih b (by omega) e

theorem avg (G H : Simple) (x y B : V) (f : Mat) (a b : Nat)
    (bs : B.Sublist y) (dom : Dom G H x y f (a+b))
    (mb : ∀ j ∈ B, row (flip f) x j = b) (i : Nat) (hi : i ∈ x) :
    B.length*a ≤ sum y (fun j => f i j * deg H B j) := by
  rw [← cross, ← con]
  apply le
  intro j hj
  have e := mb j hj
  have z := (dom i hi j (bs.subset hj)).2
  have t := own G x i hi (flip f j)
  unfold row horiz flip at *
  omega

theorem swapDom {G H : Simple} {x y : V} {f : Mat} {a b : Nat}
    (dom : Dom G H x y f (a+b)) : Dom H G y x (flip f) (b+a) := by
  intro j hj i hi
  have z := dom i hi j hj
  change f i j ≤ b+a ∧ b+a ≤ f i j + horiz G x (flip f) j i + horiz H y f i j
  omega

theorem findFull (G H : Simple) (x y A B : V) (f : Mat) (a : Nat)
    (asub : A.Sublist x) (bs : B.Sublist y)
    (la : 0 < A.length) (lb : 0 < B.length)
    (dom : Dom G H x y f (a+1))
    (ma : ∀ i ∈ A, row f y i = a) (mb : ∀ j ∈ B, row (flip f) x j = 1) :
    ∃ i ∈ x, coeff G A i = 0 := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil B (by intro p; simp [p] at lb)
  have b := avg H G y x A (flip f) 1 a asub (swapDom dom) ma j (bs.subset hj)
  have z := mb j hj
  unfold row at z
  apply Classical.byContradiction
  intro fail
  have t : sum x (fun i => flip f j i * deg G A i) ≤
      sum x (fun i => (A.length-1)*flip f j i) := by
    apply le
    intro i hi
    have p : coeff G A i ≠ 0 := fun e => fail ⟨i,hi,e⟩
    unfold coeff wt at p
    rw [Nat.mul_comm (flip f j i)]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [mul,z] at t
  omega

theorem budget (G H : Simple) (x y A B : V) (f : Mat) (a d : Nat)
    (asub : A.Sublist x) (bs : B.Sublist y)
    (ca : (x.length-d)*A.length ≤ sum x (coeff G A))
    (cb : (y.length-d)*B.length ≤ sum y (coeff H B))
    (la : 0 < A.length) (lb : 0 < B.length)
    (dom : Dom G H x y f (a+1))
    (ma : ∀ i ∈ A, row f y i = a) (mb : ∀ j ∈ B, row (flip f) x j = 1)
    (w : mass x y f ≤ a*(x.length-d)+(y.length-d)+1) :
    sum y (coeff H B) ≤ (y.length-d+1)*B.length ∧
    ∃ i ∈ x, ∀ j ∈ y, f i j ≤ 2 := by
  let P := A.length*B.length
  let c := charge G H A B f
  let F := fun j => A.length * coeff H B j
  let R := fun j i => P*f i j - c i j
  let T := fun j => sum x (R j)
  have sc (i j : Nat) : c i j + charge H G B A (flip f) j i ≤ P*f i j := by
    have z := scalar A.length B.length (deg G A i) (deg H B j)
      (List.length_filter_le _ _) (List.length_filter_le _ _)
    have t := Nat.mul_le_mul_right (f i j) z
    unfold c P charge flip coeff
    grind
  have p (j : Nat) (hj : j ∈ y) : F j ≤ T j := by
    have z := avg H G y x A (flip f) 1 a asub (swapDom dom) ma j hj
    rw [Nat.mul_one] at z
    have e := Nat.mul_le_mul_left (coeff H B j) z
    rw [← mul,Nat.mul_comm _ A.length] at e
    apply Nat.le_trans e
    apply le
    intro i _
    have u := sc i j
    change charge H G B A (flip f) j i ≤ P*f i j - c i j
    omega
  have full : sum y T + mass x y c = P*mass x y f := by
    rw [turn x y c,turn x y f]
    unfold mass T
    rw [← add,← mul]
    apply eq
    intro j _
    rw [← add,← mul]
    apply eq
    intro i _
    have u := sc i j
    change P*f i j - c i j + c i j = P*f i j
    omega
  have lower := chargeBound G H x y A B f a 1 d bs ca dom mb
  change P*(a*(x.length-d)) ≤ mass x y c at lower
  have upper := Nat.mul_le_mul_left P w
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at upper
  have small : sum y T ≤ P*(y.length-d)+P := by omega
  have total : sum y F = A.length*sum y (coeff H B) := mul _ _ _
  have base : P*(y.length-d) ≤ sum y F := by
    rw [total]
    unfold P
    rw [Nat.mul_assoc,Nat.mul_comm B.length]
    exact Nat.mul_le_mul_left _ cb
  constructor
  · have u := le p
    apply Nat.le_of_mul_le_mul_left _ la
    rw [← total,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_comm (y.length-d),← Nat.mul_assoc]
    change _ ≤ P*(y.length-d)+P
    omega
  obtain ⟨i,hi,e⟩ := findFull G H x y A B f a asub bs la lb dom ma mb
  refine ⟨i,hi,?_⟩
  intro j hj
  have u := peak p (show sum y T ≤ sum y F + P by omega) j hj
  have z : R j i ≤ T j := by
    have t : [i].Sublist x := List.singleton_sublist.mpr hi
    simpa [sum,T] using sub t (R j)
  have v : F j ≤ P := Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have r : R j i = P*f i j := by simp [R,c,charge,e]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos la lb)
  change P*f i j ≤ P*2
  omega

#print axioms budget
end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 1000000

def miss (H : Simple) (B : V) (j : Nat) := B.length-deg H B j

theorem eraseSum (t : V) (g : Nat → Nat) (j : Nat) (hj : j ∈ t) :
    sum t g = g j + sum (t.erase j) g := by
  induction t with
  | nil => simp at hj
  | cons i l ih =>
    by_cases e : i=j
    · subst i; simp [sum]
    · have z := ih (by simpa [Ne.symm e] using hj)
      simp [sum,e,z,Nat.add_left_comm]

theorem trim (t : V) (d N : Nat) (g : Nat → Nat)
    (hd : 2 ≤ d) (len : d-1 ≤ t.length) (cap : t.length ≤ d+1)
    (budget : 2*sum t g + (d-1)*N ≤ t.length*N) :
    ∃ X : V, X.Sublist t ∧ X.length=d-1 ∧ (d+1)*sum X g ≤ d*N := by
  have a : (d-1)*N+N=d*N := by
    rw [← Nat.succ_mul,show (d-1).succ=d by omega]
  have b : sum t g ≤ N := by
    have z := Nat.mul_le_mul_right N cap
    rw [Nat.succ_mul] at z
    omega
  have take (l : V) (p : l.Sublist t) (u : d-1 ≤ l.length)
      (z : (d+1)*sum l g ≤ d*N) :
      ∃ X : V, X.Sublist t ∧ X.length=d-1 ∧ (d+1)*sum X g ≤ d*N := by
    have h := List.take_sublist (d-1) l
    exact ⟨_,h.trans p,by rw [List.length_take,Nat.min_eq_left u],
      Nat.le_trans (Nat.mul_le_mul_left _ (sub h g)) z⟩
  by_cases e : t.length ≤ d
  · apply take t (.refl _) len
    have z := Nat.mul_le_mul_right N e
    have k := Nat.mul_le_mul_left d (show 2*sum t g ≤ N by omega)
    have v := Nat.mul_le_mul_right (sum t g) (show d+1 ≤ d*2 by omega)
    rw [Nat.mul_assoc] at v
    omega
  have n : t.length=d+1 := by omega
  by_cases z : (d+1)*sum t g ≤ d*N
  · exact take t (.refl _) len z
  have existsHigh : ∃ j ∈ t, sum t g ≤ (d+1)*g j := by
    apply Classical.byContradiction
    intro nope
    have p : sum t (fun i => (d+1)*g i) ≤ sum t (fun _ => sum t g-1) := by
      apply le
      intro i hi
      have v : ¬ sum t g ≤ (d+1)*g i := fun e => nope ⟨i,hi,e⟩
      omega
    rw [mul,con,n] at p
    have v := Nat.le_of_mul_le_mul_left p (by omega)
    have w : 0 < sum t g := by
      by_cases q : sum t g = 0
      · rw [q,Nat.mul_zero] at z; omega
      · omega
    omega
  obtain ⟨j,hj,v⟩ := existsHigh
  apply take (t.erase j) List.erase_sublist (by rw [List.length_erase_of_mem hj]; omega)
  have w := Nat.mul_le_mul_left d b
  rw [Nat.succ_mul] at v ⊢
  rw [eraseSum t g j hj,Nat.mul_add] at w
  rw [eraseSum t g j hj] at v
  omega


theorem selectX (G : Simple) (x y : V) (d s : Nat) (hd : 2 ≤ d)
    (ban : free G (d+1) s x y) (big : 2*errTerm d s < y.length)
    (budget : sum x (coeff G y) ≤ (x.length-d+1)*y.length) (xd : d ≤ x.length) :
    ∃ X : V, X.Sublist x ∧ X.length=d-1 ∧ (d+1)*sum X (miss G y) ≤ d*y.length := by
  let p := fun i => decide (y.length < 2*deg G y i)
  let t := x.filter p
  let z := x.filter (fun i => !p i)
  let h := 16*(d+1)
  have bound (l : V) (sl : l.Sublist t) (len : l.length ≤ h) :
      sum l (deg G y) ≤ d*y.length + errTerm d s := by
    have f : free G (d+1) s l y :=
      fun a b ha => ban a b (ha.trans (sl.trans List.filter_sublist))
    have e := density G s h l y d len f
    exact Nat.le_trans e (Nat.add_le_add_left (Nat.mul_le_mul_right (h*s)
      (Nat.pow_le_pow_right (by decide : 0 < 2) len)) _)
  have len : t.length ≤ h := by
    apply Classical.byContradiction
    intro fail
    let l := t.take h
    have sl : l.Sublist t := List.take_sublist _ _
    have n : l.length = h := by simp only [l,List.length_take]; omega
    have a := bound l sl (Nat.le_of_eq n)
    have b : sum l (fun _ => y.length) ≤ sum l (fun i => 2*deg G y i) := by
      apply le
      intro i hi
      exact Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp (sl.subset hi)).2)
    rw [con,mul,n] at b
    unfold h at b
    rw [Nat.mul_assoc,Nat.succ_mul d] at b
    omega
  have a := bound t (.refl _) len
  have b : sum t (coeff G y) + 2*sum t (deg G y) = 2*(t.length*y.length) := by
    rw [← mul, ← add, ← con]
    rw [← mul]
    apply eq
    intro i hi
    have u : y.length < 2*deg G y i := of_decide_eq_true (List.mem_filter.mp hi).2
    have v : deg G y i ≤ y.length := List.length_filter_le _ _
    unfold coeff wt
    omega
  have c : sum z (coeff G y) = z.length*y.length := by
    rw [← con]
    apply eq
    intro i hi
    have u := (List.mem_filter.mp hi).2
    simp [p] at u
    unfold coeff wt
    omega
  have f : sum t (coeff G y) = 2*sum t (miss G y) := by
    rw [← mul]
    apply eq
    intro i hi
    have u : y.length < 2*deg G y i := of_decide_eq_true (List.mem_filter.mp hi).2
    unfold coeff wt miss
    omega
  have pl : x.length=t.length+z.length := plen x p
  rw [part x p] at budget
  change sum t (coeff G y) + sum z (coeff G y) ≤ _ at budget
  rw [c,Nat.add_mul,Nat.sub_mul,Nat.one_mul] at budget
  have q : x.length*y.length = t.length*y.length+z.length*y.length := by rw [pl,Nat.add_mul]
  have d1 : (d-1)*y.length+y.length=d*y.length := by
    rw [← Nat.succ_mul,show (d-1).succ=d by omega]
  have r := Nat.mul_le_mul_right y.length xd
  have u : 2*sum t (miss G y)+(d-1)*y.length ≤ t.length*y.length := by omega
  have v : d-1 ≤ t.length := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left _ _) u) (by omega)
  have w : t.length ≤ d+1 := by
    apply Classical.byContradiction
    intro bad
    have l := Nat.mul_le_mul_right y.length (show d+2 ≤ t.length by omega)
    rw [Nat.add_mul] at l
    omega
  obtain ⟨X,j,k,l⟩ := trim t d y.length (miss G y) hd v w u
  exact ⟨X,j.trans List.filter_sublist,k,l⟩

theorem meet (H : Simple) (X B : V) :
    ∃ S : V, S.Sublist B ∧ (∀ i ∈ X, ∀ j ∈ S, H.edge i j = true) ∧
      B.length ≤ S.length + sum X (miss H B) := by
  induction X with
  | nil => exact ⟨B,.refl _,by simp,by simp [sum]⟩
  | cons i X ih =>
    obtain ⟨S,sl,p,q⟩ := ih
    refine ⟨S.filter (H.edge i),List.filter_sublist.trans sl,?_,?_⟩
    · intro v hv j hj
      rcases List.mem_cons.mp hv with e|e
      · subst v; exact (List.mem_filter.mp hj).2
      · exact p v e j (List.mem_filter.mp hj).1
    · have t := plen S (H.edge i)
      have a := plen B (H.edge i)
      have b := (sl.filter (fun j => !H.edge i j)).length_le
      rw [sum]
      unfold miss deg at *
      omega

end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 1000000

theorem embed (l y : V) (nd : l.Nodup) (suby : l ⊆ y) :
    ∃ z : V, z.Sublist y ∧ z.length=l.length ∧ z ⊆ l := by
  have u : l.length ≤ (y.filter (fun i => decide (i ∈ l))).length := by
    induction l generalizing y with
    | nil => simp
    | cons i l ih =>
      have hi := suby (by simp : i ∈ i::l)
      have t := ih (y.erase i) (List.nodup_cons.mp nd).2 (by
        intro j hj
        have e : j ≠ i := by intro h; subst j; exact (List.nodup_cons.mp nd).1 hj
        exact (List.mem_erase_of_ne e).mpr (suby (by simp [hj])))
      let p := fun j => decide (j ∈ i::l)
      have e : (y.erase i).filter p = (y.filter p).erase i := by
        have hp : p i = true := by simp [p]
        clear t ih suby hi
        induction y with
        | nil => simp
        | cons j y ih =>
          by_cases h : j=i
          · subst j; simp [hp]
          · cases q : p j <;> simp [q,h,ih]
      have inc : ((y.erase i).filter (fun j => decide (j ∈ l))).Sublist ((y.erase i).filter p) := by
        have a := List.filter_sublist (l := y.erase i) (p := fun j => decide (j ∈ l))
        have b := a.filter p
        rw [List.filter_eq_self.mpr (by
          intro j hj
          have w := (List.mem_filter.mp hj).2
          simp [p,of_decide_eq_true w])] at b
        exact b
      have w := inc.length_le
      rw [e,List.length_erase_of_mem (by simp [p,hi] : i ∈ y.filter p)] at w
      have z : 0 < (y.filter p).length := List.length_filter_pos_iff.mpr ⟨i,hi,by simp [p]⟩
      change l.length+1 ≤ (y.filter p).length
      omega
  let p := fun i => decide (i ∈ l)
  have sl := List.take_sublist l.length (y.filter p)
  exact ⟨_,sl.trans List.filter_sublist,by rw [List.length_take,Nat.min_eq_left u],
    fun i hi => of_decide_eq_true (List.mem_filter.mp (sl.subset hi)).2⟩

theorem twoCommon (H : Simple) (y X S : V) (d s : Nat) (hd : 2 ≤ d)
    (ban : free H (d+1) s y y) (nd : y.Nodup) (sx : X.Sublist y)
    (ss : S.Sublist y) (len : X.length=d-1)
    (p : ∀ i ∈ X, ∀ j ∈ S, H.edge i j = true)
    (i j : Nat) (hi : i ∈ y) (hj : j ∈ y) (ni : i ∉ X) (nj : j ∉ X) (e : i ≠ j) :
    deg H (S.filter (H.edge i)) j ≤ s-1 := by
  have a : (i::j::X).Nodup := by simp [ni,nj,e,nd.sublist sx]
  obtain ⟨z,hz,l,v⟩ := embed (i::j::X) y a (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hi
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hj
    exact sx.subset hu)
  let T := (S.filter (H.edge i)).filter (H.edge j)
  have b : T.length < s := by
    apply ban z T hz (List.filter_sublist.trans (List.filter_sublist.trans ss))
      (by simp only [l,List.length_cons,len]; omega)
    intro u hu w hw
    obtain ⟨t,r⟩ := List.mem_filter.mp hw
    obtain ⟨g,h⟩ := List.mem_filter.mp t
    rcases List.mem_cons.mp (v hu) with rfl|k
    · exact h
    rcases List.mem_cons.mp k with rfl|k
    · exact r
    exact p _ k w g
  exact Nat.le_sub_one_of_lt b

theorem unitSum (l : V) (p : Nat → Bool) :
    sum l (fun i => if p i then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons i l ih => cases e : p i <;> simp [sum,e,ih,Nat.add_comm]

theorem diagonalSum (l : V) (nd : l.Nodup) (i c : Nat) :
    sum l (fun j => if j=i then c else 0) ≤ c := by
  induction l with
  | nil => simp [sum]
  | cons j l ih =>
    rw [sum]
    by_cases p : j=i
    · subst j
      have t := (List.nodup_cons.mp nd).1
      have a : sum l (fun j => if j=i then c else 0) = sum l (fun _ => 0) := by
        apply eq
        intro j hj
        have v : j≠i := by intro h; subst j; exact t hj
        simp [v]
      simp [a,con]
    · simpa [p] using ih (List.nodup_cons.mp nd).2

theorem paths (H : Simple) (S Y : V) (s q : Nat) (nd : Y.Nodup)
    (common : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → deg H (S.filter (H.edge i)) j ≤ s-1)
    (large : 8 ≤ q) (low : ∀ i ∈ S, q ≤ 4*deg H Y i) :
    S.length*(q*q) ≤ 32*(Y.length*(Y.length*(s-1))) := by
  have tr (l : V) : sum l (deg H Y) = sum Y (deg H l) := by
    simpa [con,deg] using cross H l Y (fun _ => 1)
  have p (i : Nat) (hi : i ∈ Y) :
      sum (S.filter (H.edge i)) (deg H Y) ≤ Y.length*(s-1)+deg H S i := by
    rw [tr]
    have u : sum Y (deg H (S.filter (H.edge i))) ≤
        sum Y (fun j => (s-1)+(if j=i then deg H S i else 0)) := by
      apply le
      intro j hj
      by_cases h : j=i
      · subst j
        have z := List.length_filter_le (H.edge i) (S.filter (H.edge i))
        simp only [if_true]
        unfold deg
        omega
      · simpa [h] using common i hi j hj (Ne.symm h)
    rw [add,con] at u
    exact Nat.le_trans u (Nat.add_le_add (Nat.le_refl _) (diagonalSum _ nd i _))
  have b := le p
  rw [cross,add,con,← tr S] at b
  have t (i : Nat) (hi : i ∈ S) : q*q+32*deg H Y i ≤ 32*(deg H Y i*deg H Y i) := by
    have a := low i hi
    have v := Nat.mul_le_mul a a
    have c := Nat.mul_le_mul_left (deg H Y i) (show 2 ≤ deg H Y i by omega)
    grind
  have e := le t
  rw [add,con,mul,mul] at e
  omega

theorem degreeFloor (H : Simple) (y X : V) (w : Nat → Nat) (q d j : Nat)
    (nd : y.Nodup) (cap : ∀ i ∈ y, w i ≤ 2)
    (len : X.length=d-1) (big : 16*d ≤ q)
    (cov : q ≤ sum (y.filter (H.edge j)) w) :
    q ≤ 4*deg H (y.filter (fun i => !decide (i ∈ X))) j := by
  let l := y.filter (H.edge j)
  let p := fun i => decide (i ∈ X)
  have a : sum l w ≤ sum l (fun _ => 2) :=
    le fun i hi => cap _ (List.mem_filter.mp hi).1
  rw [con] at a
  have e := plen l p
  have u : (l.filter p).Sublist X ∨ (l.filter p).length ≤ X.length := by
    right
    obtain ⟨z,sl,hz,_⟩ := embed (l.filter p) X
      ((nd.sublist (show l.Sublist y from List.filter_sublist)).sublist List.filter_sublist)
      (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    exact hz ▸ sl.length_le
  have b : (l.filter p).length ≤ X.length := u.elim (fun h => h.length_le) id
  have v : l.filter (fun i => !p i) = (y.filter (fun i => !p i)).filter (H.edge j) := by
    unfold l
    rw [List.filter_filter,List.filter_filter]
    simp [Bool.and_comm]
  change q ≤ sum l w at cov
  rw [v] at e
  change q ≤ 4*((y.filter (fun i => !p i)).filter (H.edge j)).length
  omega

end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 2000000

theorem countEnd (n m d s q u : Nat) (hn : 6 ≤ n) (hm : m ≤ n+2)
    (hs : n ≤ 2*((d+1)*u))
    (pairs : u*(q*q) ≤ 32*(m*(m*(s-1)))) :
    q*q ≤ 128*(d+1)*(s-1)*n := by
  have z := Nat.mul_le_mul_right (q*q) hs
  have a := Nat.mul_le_mul_left (2*(d+1)) pairs
  have p := Nat.mul_le_mul hm hm
  have t := Nat.mul_le_mul_right n hn
  have b : m*m ≤ 2*(n*n) := by grind
  have c := Nat.mul_le_mul_left (64*(d+1)*(s-1)) b
  apply Nat.le_of_mul_le_mul_left (c:=n) _ (by omega)
  grind

theorem fromMinima (G H : Simple) (x y A B : V) (f : Mat) (q d s : Nat)
    (hn : 6 ≤ x.length) (hd : 2 ≤ d) (large : 16*d ≤ q) (nx : d ≤ x.length) (ny : y.length=x.length+2)
    (nd : y.Nodup) (asub : A.Sublist x) (bs : B.Sublist y)
    (gx : free G (d+1) s x x) (hy : free H (d+1) s y y)
    (la : 2*errTerm d s < A.length) (lb : 2*errTerm d s < B.length)
    (sz : x.length ≤ 2*B.length)
    (dom : Dom G H x y f (q+1))
    (ma : ∀ i ∈ A, row f y i = q) (mb : ∀ j ∈ B, row (flip f) x j = 1)
    (w : mass x y f ≤ q*(x.length-d)+(y.length-d)+1) :
    q*q ≤ 128*(d+1)*(s-1)*x.length := by
  have ga : free G (d+1) s x A := fun p u sl st => gx p u sl (st.trans asub)
  have gb : free H (d+1) s y B := fun p u sl st => hy p u sl (st.trans bs)
  obtain ⟨cost,i,hi,cap⟩ := budget G H x y A B f q d asub bs
    (coeffSum G x A d s ga la) (coeffSum H y B d s gb lb)
    (by omega) (by omega) dom ma mb w
  obtain ⟨X,sx,len,small⟩ := selectX H y B d s hd gb lb cost (by omega)
  obtain ⟨S,sl,p,u⟩ := meet H X B
  have size : x.length ≤ 2*((d+1)*S.length) := by
    have t := Nat.mul_le_mul_left (d+1) u
    rw [Nat.mul_add,Nat.succ_mul d B.length] at t
    omega
  let Y := y.filter (fun j => !decide (j ∈ X))
  have subY : Y.Sublist y := List.filter_sublist
  have out (j : Nat) (hj : j ∈ Y) : j ∉ X := by
    have t := (List.mem_filter.mp hj).2
    simpa using t
  have com (v : Nat) (hv : v ∈ Y) (j : Nat) (hj : j ∈ Y) (e : v≠j) :
      deg H (S.filter (H.edge v)) j ≤ s-1 :=
    twoCommon H y X S d s hd hy nd sx (sl.trans bs) len p v j
      (subY.subset hv) (subY.subset hj) (out v hv) (out j hj) e
  have low (j : Nat) (hj : j ∈ S) : q ≤ 4*deg H Y j := by
    apply degreeFloor H y X (f i) q d j nd cap len large
    have b := mb j (sl.subset hj)
    have z := (dom i hi j ((sl.trans bs).subset hj)).2
    have t := own G x i hi (flip f j)
    unfold row horiz flip at *
    omega
  exact countEnd _ _ _ _ _ _ (by omega) (by have t := subY.length_le; omega)
    size (paths H S Y s q (nd.sublist subY) com (by omega) low)

theorem quadratic (G H : Simple) (x y : V) (f : Mat) (k r s : Nat)
    (hr : 3 ≤ r) (hk : 16*(r-1)+1 ≤ k)
    (big : threshold r s k ≤ x.length) (ny : y.length=x.length+2)
    (nd : y.Nodup) (gx : free G r s x x) (hy : free H r s y y)
    (dom : Dom G H x y f k) (w : mass x y f ≤ k*(x.length-(r-1))+3) :
    (k-1)*(k-1) ≤ 128*r*(s-1)*x.length := by
  cases r with
  | zero => omega
  | succ d =>
    simp only [Nat.succ_sub_one] at hk w
    have hd : 2 ≤ d := by omega
    have big1 : onset (d+1) s k ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) big
    have big2 : 4*errTerm d s+2 ≤ x.length := Nat.le_trans (Nat.le_max_right _ _) big
    have t : 16*(16*(d+1))*k ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) big1
    have p := Nat.mul_le_mul_left (16*(16*(d+1))) (show 2 ≤ k by omega)
    have nx : d ≤ x.length := by omega
    have hn : 6 ≤ x.length := by omega
    have small : mass x y f < k*x.length := by
      have v := Nat.mul_le_mul_left k hd
      have e : k*(x.length-d)+k*d=k*x.length := by rw [← Nat.mul_add,Nat.sub_add_cancel nx]
      omega
    obtain ⟨a,b,ma,mb,e,ex,_⟩ := compressGraph G H x y f k (d+1) s (by omega) (by omega)
      (by omega) big1 gx hy dom small
    obtain ⟨a',b',ma',mb',_,pos,v⟩ := weighted G H x y f k d s (by omega) (by omega)
      (by omega) big gx hy dom small
    have uniq {l : V} {g : Nat → Nat} {a b : Nat} (m : minimum l g a) (n : minimum l g b) : a=b := by
      obtain ⟨i,hi,u⟩ := m.2
      obtain ⟨j,hj,t⟩ := n.2
      exact Nat.le_antisymm (t ▸ m.1 j hj) (u ▸ n.1 i hi)
    have u := uniq ma ma'
    have j := uniq mb mb'
    subst a'
    subst b'
    rw [show y.length-d=x.length-d+2 by omega, Nat.mul_add] at v
    rw [← e,Nat.add_mul] at w
    have bp : b=1 := by omega
    subst b
    subst k
    simp only [Nat.succ_sub_one]
    let A := x.filter (fun i => !decide (a < row f y i))
    let B := y.filter (fun j => !decide (1 < row (flip f) x j))
    have pa : x.length = above x (row f y) a + A.length := plen _ _
    have pb : y.length = above y (row (flip f) x) 1 + B.length := plen _ _
    rw [Nat.mul_assoc 16 (16*(d+1))] at t
    rw [Nat.mul_assoc 6 (16*(d+1))] at ex
    apply fromMinima G H x y A B f a d s (by omega) hd (by omega) nx ny nd
      List.filter_sublist List.filter_sublist gx hy (by omega) (by omega) (by omega) dom
    · intro i hi
      obtain ⟨h,u⟩ := List.mem_filter.mp hi
      have z := ma.1 i h
      simp at u
      omega
    · intro j hj
      obtain ⟨h,u⟩ := List.mem_filter.mp hj
      have z := mb.1 j h
      simp at u
      omega
    · omega

#print axioms quadratic
end AMIG.Graph

namespace AMIG.Graph

/-- Only the orders (n,n+2) and only the upper half of the proposed
    eventual formula are required. -/
def Begins (r s k N : Nat) :=
  ∀ n, N ≤ n → ∃ G H : Simple, ∃ f : Mat,
    free G r s (List.range n) (List.range n) ∧
    free H r s (List.range (n+2)) (List.range (n+2)) ∧
    Dom G H (List.range n) (List.range (n+2)) f k ∧
    mass (List.range n) (List.range (n+2)) f ≤ k*(n-(r-1))+3

def linearFactor (r s : Nat) := 16*(16*r)+4*errTerm (r-1) s+2
def barrier (r s : Nat) := 128*r*(s-1)
def startK (r s : Nat) := 16*(r-1)+2+2*barrier r s*linearFactor r s

theorem thresholdLinear (r s k : Nat) (hr : 3 ≤ r) (hk : 1 ≤ k) :
    threshold r s k ≤ linearFactor r s*k := by
  have a := Nat.mul_le_mul_left (4*errTerm (r-1) s+2) hk
  have e := Nat.sub_add_cancel (show 1 ≤ r from by omega)
  unfold threshold onset linearFactor
  simp only [Nat.add_mul] at a ⊢
  unfold errTerm at *
  rw [e] at *
  omega

theorem onsetLower (r s k N : Nat) (hr : 3 ≤ r) (_hs : r ≤ s)
    (hk : startK r s ≤ k) (h : Begins r s k N) :
    (k-1)*(k-1) ≤ 128*r*(s-1)*N := by
  unfold startK at hk
  have q : 0 < k-1 := by omega
  let t := threshold r s k
  let n := max N t
  obtain ⟨G,H,f,g,b,d,w⟩ := h n (Nat.le_max_left _ _)
  have big : threshold r s k ≤ (List.range n).length := by
    rw [List.length_range]; exact Nat.le_max_right _ _
  have e := quadratic G H (List.range n) (List.range (n+2)) f k r s hr (by omega)
    big (by simp) List.nodup_range g b d (by simpa using w)
  rw [List.length_range] at e
  have a : t ≤ linearFactor r s * k := thresholdLinear r s k hr (by omega)
  have u := Nat.mul_le_mul_left (barrier r s) a
  have v := Nat.mul_le_mul_left (barrier r s*linearFactor r s) (show k ≤ 2*(k-1) by omega)
  have z := Nat.mul_lt_mul_of_pos_right
    (show 2*barrier r s*linearFactor r s < k-1 by omega) q
  have strict : barrier r s*t < (k-1)*(k-1) := by grind
  change _ ≤ barrier r s*n at e
  have y : t ≤ N := by
    by_cases c : N ≤ t
    · change _ ≤ barrier r s * max N t at e
      rw [Nat.max_eq_right c] at e
      omega
    · omega
  unfold n at e
  rw [Nat.max_eq_left y] at e
  exact e

#print axioms onsetLower
end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 1500000

def centers (G : Simple) (x y : V) := x.filter (fun i => decide (y.length < 2*deg G y i))

theorem rigidCoeff (G : Simple) (x y : V) (d s : Nat)
    (ban : free G (d+1) s x y) (big : 2*errTerm d s < y.length)
    (budget : sum x (coeff G y) ≤ (x.length-d)*y.length) (xd : d ≤ x.length) (nd : x.Nodup) :
    (centers G x y).length = d ∧
    (∀ i ∈ centers G x y, deg G y i = y.length) ∧
    (∀ i ∈ x, i ∉ centers G x y → 2*deg G y i < y.length) := by
  let p := fun i => decide (y.length < 2*deg G y i)
  let t := x.filter p
  let z := x.filter (fun i => !p i)
  let h := 16*(d+1)
  have bound (l : V) (sl : l.Sublist t) (len : l.length ≤ h) :
      sum l (deg G y) ≤ d*y.length + errTerm d s := by
    have f : free G (d+1) s l y :=
      fun a b ha => ban a b (ha.trans (sl.trans List.filter_sublist))
    have e := density G s h l y d len f
    exact Nat.le_trans e (Nat.add_le_add_left (Nat.mul_le_mul_right (h*s)
      (Nat.pow_le_pow_right (by decide : 0 < 2) len)) _)
  have len : t.length ≤ h := by
    apply Classical.byContradiction
    intro fail
    let l := t.take h
    have sl : l.Sublist t := List.take_sublist _ _
    have n : l.length = h := by simp only [l,List.length_take]; omega
    have a := bound l sl (Nat.le_of_eq n)
    have b : sum l (fun _ => y.length) ≤ sum l (fun i => 2*deg G y i) := by
      apply le
      intro i hi
      exact Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp (sl.subset hi)).2)
    rw [con,mul,n] at b
    unfold h at b
    rw [Nat.mul_assoc,Nat.succ_mul d] at b
    omega
  have a := bound t (.refl _) len
  have b : sum t (coeff G y) + 2*sum t (deg G y) = 2*(t.length*y.length) := by
    rw [← mul, ← add, ← con]
    rw [← mul]
    apply eq
    intro i hi
    have u : y.length < 2*deg G y i := of_decide_eq_true (List.mem_filter.mp hi).2
    have v : deg G y i ≤ y.length := List.length_filter_le _ _
    unfold coeff wt
    omega
  have c : sum z (coeff G y) = z.length*y.length := by
    rw [← con]
    apply eq
    intro i hi
    have u := (List.mem_filter.mp hi).2
    simp [p] at u
    unfold coeff wt
    omega

  have pl : x.length=t.length+z.length := plen x p
  rw [part x p] at budget
  change sum t (coeff G y) + sum z (coeff G y) ≤ _ at budget
  rw [c,Nat.sub_mul] at budget
  have q : x.length*y.length = t.length*y.length+z.length*y.length := by rw [pl,Nat.add_mul]
  have r := Nat.mul_le_mul_right y.length xd
  have v : d ≤ t.length := Nat.le_of_mul_le_mul_right (show d*y.length ≤ t.length*y.length by omega) (by omega)
  have w : t.length = d := by
    by_cases e : d+1 ≤ t.length
    · have l := Nat.mul_le_mul_right y.length e
      rw [Nat.succ_mul] at l
      omega
    · omega
  rw [w] at b q
  have zero : sum t (coeff G y) = 0 := by omega
  refine ⟨w,?_,?_⟩
  · intro i hi
    have e : [i].Sublist t := List.singleton_sublist.mpr hi
    have u := sub e (coeff G y)
    simp only [sum,Nat.add_zero,zero] at u
    have l : deg G y i ≤ y.length := List.length_filter_le _ _
    unfold coeff wt at u
    omega
  · intro i hi no
    have nt : i ∉ t := no
    have sl : t.Sublist x := List.filter_sublist
    have e : (i::t).Nodup := List.nodup_cons.mpr ⟨nt,nd.sublist sl⟩
    have f : (i::t) ⊆ x := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|u
      · exact hi
      · exact sl.subset u
    have bound' : free G (d+1) s (i::t) y := by
      intro l u lp up nl all
      have eqn := lp.eq_of_length (by simp [w,nl])
      subst l
      obtain ⟨a',p',l',b'⟩ := embed (i::t) x e f
      exact ban a' u p' up (by simp [l',w]) (fun j hj => all j (b' hj))
    have k := density G s h (i::t) y d (by simp [w,h];omega) bound'
    have u := Nat.mul_le_mul_right (h*s)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show (i::t).length ≤ h by simp [w,h];omega))
    have k' := Nat.le_trans k (Nat.add_le_add_left u _)
    change sum (i::t) (deg G y) ≤ d*y.length + errTerm d s at k'
    rw [sum] at k'
    omega

theorem tightPoint {l : V} {f g : Nat → Nat} (p : ∀ i ∈ l, f i ≤ g i)
    (s : sum l g ≤ sum l f) (i : Nat) (hi : i ∈ l) : f i = g i :=
  Nat.le_antisymm (p i hi) (by simpa using peak p (c:=0) (by simpa) i hi)

theorem tight (G H : Simple) (x y A B : V) (f : Mat) (a b d : Nat)
    (asub : A.Sublist x) (bs : B.Sublist y)
    (ca : (x.length-d)*A.length ≤ sum x (coeff G A))
    (cb : (y.length-d)*B.length ≤ sum y (coeff H B))
    (la : 0 < A.length) (lb : 0 < B.length) (pa : 0 < a)
    (dom : Dom G H x y f (a+b))
    (ma : ∀ i ∈ A, row f y i = a) (mb : ∀ j ∈ B, row (flip f) x j = b)
    (w : mass x y f ≤ a*(x.length-d)+b*(y.length-d)) :
    sum x (coeff G A) ≤ (x.length-d)*A.length ∧
    ∀ i ∈ x, ∀ j ∈ y, charge G H A B f i j + charge H G B A (flip f) j i =
      (A.length*B.length)*f i j := by
  let P := A.length*B.length
  let c := charge G H A B f
  let v := charge H G B A (flip f)
  have sc (i j : Nat) : c i j + v j i ≤ P*f i j := by
    have z := scalar A.length B.length (deg G A i) (deg H B j)
      (List.length_filter_le _ _) (List.length_filter_le _ _)
    have t := Nat.mul_le_mul_right (f i j) z
    unfold c v P charge flip coeff
    grind
  have point (i : Nat) (_hi : i ∈ x) :
      sum y (c i)+sum y (flip v i) ≤ P*sum y (f i) := by
    rw [← add,← mul]
    exact le fun j _ => sc i j
  have z := le point
  rw [add,mul] at z
  change mass x y c + mass x y (flip v) ≤ P*mass x y f at z
  have u : B.length*a*sum x (coeff G A) ≤ mass x y c := by
    rw [← mul]
    apply le
    intro i hi
    have h := Nat.mul_le_mul_left (coeff G A i) (avg G H x y B f a b bs dom mb i hi)
    rw [← mul,Nat.mul_comm _ (B.length*a)] at h
    exact h
  have q := chargeBound H G y x B A (flip f) b a d asub cb (swapDom dom) ma
  rw [Nat.mul_comm B.length,turn] at q
  change P*(b*(y.length-d)) ≤ mass x y (flip v) at q
  have e := Nat.mul_le_mul_left P w
  rw [Nat.mul_add] at e
  have ar : P*(a*(x.length-d)) = B.length*a*((x.length-d)*A.length) := by unfold P; grind
  rw [ar] at e
  have j := Nat.mul_le_mul_left (B.length*a) ca
  constructor
  · exact Nat.le_of_mul_le_mul_left (by omega) (Nat.mul_pos lb pa)
  intro i hi j' hj
  have l : P*mass x y f ≤ mass x y c + mass x y (flip v) := by omega
  unfold mass at l
  rw [← mul,← add] at l
  have r := tightPoint point l i hi
  rw [← add,← mul] at r
  exact tightPoint (fun j _ => sc i j) (Nat.le_of_eq r.symm) j' hj

def heavy (G : Simple) (y : V) (i : Nat) := decide (y.length < 2*deg G y i)
def outer (G : Simple) (x y : V) := x.filter (fun i => !heavy G y i)

theorem splitSize (G : Simple) (x y : V) :
    x.length = (centers G x y).length + (outer G x y).length := plen x (heavy G y)

theorem zeroCorner (G H : Simple) (x y A B : V) (f : Mat)
    (la : 0 < A.length) (lb : 0 < B.length)
    (ca : ∀ i ∈ centers G x A, deg G A i = A.length)
    (cb : ∀ i ∈ centers H y B, deg H B i = B.length)
    (oa : ∀ i ∈ x, i ∉ centers G x A → 2*deg G A i < A.length)
    (ob : ∀ i ∈ y, i ∉ centers H y B → 2*deg H B i < B.length)
    (sc : ∀ i ∈ x, ∀ j ∈ y, charge G H A B f i j + charge H G B A (flip f) j i =
      (A.length*B.length)*f i j) :
    (∀ i ∈ centers G x A, ∀ j ∈ centers H y B, f i j = 0) ∧
    (∀ i ∈ outer G x A, ∀ j ∈ outer H y B, f i j = 0) := by
  constructor
  · intro i hi j hj
    have e := sc i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
    simp [charge,coeff,wt,ca i hi,cb j hj] at e
    have n := Nat.ne_of_gt la
    have m := Nat.ne_of_gt lb
    simp_all only [Nat.mul_eq_zero, false_or,eq_comm]
  intro i hi j hj
  have v := (List.mem_filter.mp hi).1
  have w := (List.mem_filter.mp hj).1
  have a := oa i v (by simp [centers]; intro _; have t := (List.mem_filter.mp hi).2; simp [heavy] at t;omega)
  have b := ob j w (by simp [centers]; intro _; have t := (List.mem_filter.mp hj).2; simp [heavy] at t;omega)
  have e := sc i v j w
  have u : coeff G A i = A.length := by unfold coeff wt; omega
  have t : coeff H B j = B.length := by unfold coeff wt; omega
  unfold charge flip at e
  rw [u,t] at e
  by_cases z : f i j = 0
  · exact z
  have g := Nat.mul_lt_mul_of_pos_left a (Nat.mul_pos lb (Nat.pos_of_ne_zero z))
  have h := Nat.mul_lt_mul_of_pos_left b (Nat.mul_pos la (Nat.pos_of_ne_zero z))
  grind

theorem minOuter (G H : Simple) (x y A B : V) (f : Mat) (a b d : Nat)
    (l : (centers G x A).length=d) (r : (centers H y B).length=d)
    (ma : minimum x (row f y) a) (mb : minimum y (row (flip f) x) b)
    (w : mass x y f ≤ a*(x.length-d)+b*(y.length-d))
    (z : ∀ i ∈ outer G x A, ∀ j ∈ outer H y B, f i j = 0) :
    ∀ i ∈ outer G x A, row f y i = a := by
  let I := outer G x A
  let J := outer H y B
  have e : mass I J f = 0 := by
    have u : mass I J f = sum I (fun _ => 0) := by
      apply eq
      intro i hi
      have k : sum J (f i) = sum J (fun _ => 0) := eq (fun j hj => z i hi j hj)
      simpa [con] using k
    simpa [con] using u
  have ov : mass I y f + mass x J f ≤ mass x y f + mass I J f := overlap x y _ _ _
  rw [turn x J f,e] at ov
  have u : J.length=y.length-d := by
    have h := splitSize H y B
    unfold J; omega
  have v : I.length=x.length-d := by
    have h := splitSize G x A
    unfold I; omega
  have b' : sum J (fun _ => b) ≤ mass J x (flip f) :=
    le fun j hj => mb.1 j (List.mem_filter.mp hj).1
  rw [con,u,Nat.mul_comm] at b'
  have m : mass I y f ≤ sum I (fun _ => a) := by
    rw [con,v,Nat.mul_comm];omega
  intro i hi
  exact (tightPoint (fun j hj => ma.1 j (List.mem_filter.mp hj).1) m i hi).symm

theorem outerBound (G : Simple) (x A : V) (d s : Nat) (nd : x.Nodup)
    (ban : free G (d+1) s x x) (l : (centers G x A).length=d)
    (ca : ∀ i ∈ centers G x A, deg G A i = A.length)
    (ot : ∀ i ∈ outer G x A, i ∈ A) (i : Nat) (hi : i ∈ outer G x A) :
    deg G (outer G x A) i ≤ s-1 := by
  have ni (v : Nat) (hv : v ∈ outer G x A) : v ∉ centers G x A := by
    have p := (List.mem_filter.mp hv).2
    intro w
    have t := (List.mem_filter.mp w).2
    change heavy G A v = true at t
    simp [t] at p
  have subc : (centers G x A).Sublist x := List.filter_sublist
  have subo : (outer G x A).Sublist x := List.filter_sublist
  have u : (i::centers G x A).Nodup := List.nodup_cons.mpr ⟨ni i hi,nd.sublist subc⟩
  obtain ⟨z,p,e,h⟩ := embed (i::centers G x A) x u (by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|b
    · exact subo.subset hi
    · exact subc.subset b)
  apply Nat.le_sub_one_of_lt
  apply ban z _ p (List.filter_sublist.trans subo) (by simp [e,l])
  intro v hv w hw
  rcases List.mem_cons.mp (h hv) with rfl|b
  · exact (List.mem_filter.mp hw).2
  have t : A.filter (G.edge v) = A := List.filter_sublist.eq_of_length (ca v b)
  exact List.filter_eq_self.mp t w (ot w (List.mem_filter.mp hw).1)

theorem ratio (G H : Simple) (x y A B : V) (f : Mat) (a b d s : Nat)
    (nd : x.Nodup) (ban : free G (d+1) s x x)
    (l : (centers G x A).length=d) (r : (centers H y B).length=d)
    (ca : ∀ i ∈ centers G x A, deg G A i = A.length)
    (ot : ∀ i ∈ outer G x A, i ∈ A)
    (m : ∀ i ∈ outer G x A, row f y i = a)
    (z : ∀ i ∈ centers G x A, ∀ j ∈ centers H y B, f i j = 0)
    (pos : d < x.length) (dom : Dom G H x y f (a+b)) :
    d*b ≤ (s-1)*a := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil (outer G x A) (by
    intro e
    have v := splitSize G x A
    rw [e,l,List.length_nil] at v
    omega)
  have de := outerBound G x A d s nd ban l ca ot i hi
  let C := centers H y B
  have t : sum C (fun _ => b) ≤ sum C (fun j => sum (x.filter (G.edge i)) (flip f j)) := by
    apply le
    intro j hj
    have v := (dom i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1).2
    have u := own H y j (List.mem_filter.mp hj).1 (f i)
    have a' := m i hi
    unfold row horiz at *
    omega
  rw [con,exchange] at t
  have h : C.length=d := r
  rw [h] at t
  have v : sum (x.filter (G.edge i)) (fun j => sum C (f j)) ≤
      sum (x.filter (G.edge i)) (fun j => if heavy G A j then 0 else a) := by
    apply le
    intro j hj
    split
    next w =>
      have p : j ∈ centers G x A := List.mem_filter.mpr ⟨(List.mem_filter.mp hj).1,w⟩
      have k : sum C (f j) = sum C (fun _ => 0) := eq fun u hu => z j p u hu
      simp [k,con]
    next w =>
      have p : j ∈ outer G x A := List.mem_filter.mpr ⟨(List.mem_filter.mp hj).1,by simp [w]⟩
      rw [← m j p]
      exact sub List.filter_sublist _
  have a1 (u : V) : sum u (fun j => if heavy G A j then 0 else a) =
      (u.filter (fun j => !heavy G A j)).length*a := by
    induction u with
    | nil => simp [sum]
    | cons j u ih => cases g : heavy G A j <;> simp [sum,g,ih,Nat.add_mul,Nat.add_comm]
  rw [a1,List.filter_filter] at v
  unfold deg outer at de
  rw [List.filter_filter] at de
  simp only [Bool.and_comm] at de v
  exact Nat.le_trans t (Nat.le_trans v (Nat.mul_le_mul_right a de))

def mins (x : V) (g : Nat → Nat) (a : Nat) := x.filter (fun i => !decide (a < g i))

theorem ratios (G H : Simple) (x y : V) (f : Mat) (a b d s : Nat)
    (nx : d < x.length) (ny : d < y.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G (d+1) s x x) (hy : free H (d+1) s y y)
    (ma : minimum x (row f y) a) (mb : minimum y (row (flip f) x) b)
    (pa : 0 < a) (pb : 0 < b)
    (la : 2*errTerm d s < (mins x (row f y) a).length)
    (lb : 2*errTerm d s < (mins y (row (flip f) x) b).length)
    (dom : Dom G H x y f (a+b))
    (w : mass x y f ≤ a*(x.length-d)+b*(y.length-d)) :
    d*b ≤ (s-1)*a ∧ d*a ≤ (s-1)*b := by
  let A := mins x (row f y) a
  let B := mins y (row (flip f) x) b
  have sa : A.Sublist x := List.filter_sublist
  have sb : B.Sublist y := List.filter_sublist
  change 2*errTerm d s < A.length at la
  change 2*errTerm d s < B.length at lb
  have ga : free G (d+1) s x A := fun p u sl st => gx p u sl (st.trans sa)
  have gb : free H (d+1) s y B := fun p u sl st => hy p u sl (st.trans sb)
  have ea : ∀ i ∈ A, row f y i = a := by
    intro i hi
    obtain ⟨h,u⟩ := List.mem_filter.mp hi
    have z := ma.1 i h
    simp at u
    omega
  have eb : ∀ j ∈ B, row (flip f) x j = b := by
    intro j hj
    obtain ⟨h,u⟩ := List.mem_filter.mp hj
    have z := mb.1 j h
    simp at u
    omega
  have ca := coeffSum G x A d s ga la
  have cb := coeffSum H y B d s gb lb
  have w' : mass y x (flip f) ≤ b*(y.length-d)+a*(x.length-d) := by
    rw [← turn x y f,Nat.add_comm]; exact w
  obtain ⟨ua,sc⟩ := tight G H x y A B f a b d sa sb ca cb (by omega) (by omega) pa dom ea eb w
  have ub := (tight H G y x B A (flip f) b a d sb sa cb ca (by omega) (by omega) pb
    (swapDom dom) eb ea w').1
  obtain ⟨l,ac,ao⟩ := rigidCoeff G x A d s ga la ua (Nat.le_of_lt nx) nd
  obtain ⟨r,bc,bo⟩ := rigidCoeff H y B d s gb lb ub (Nat.le_of_lt ny) md
  obtain ⟨z,v⟩ := zeroCorner G H x y A B f (by omega) (by omega) ac bc ao bo sc
  have u := minOuter G H x y A B f a b d l r ma mb w v
  have t := minOuter H G y x B A (flip f) b a d r l mb ma w' (fun j hj i hi => v i hi j hj)
  have e : ∀ i ∈ outer G x A, i ∈ A := fun i hi =>
    List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1,by simp [u i hi]⟩
  have g : ∀ j ∈ outer H y B, j ∈ B := fun j hj =>
    List.mem_filter.mpr ⟨(List.mem_filter.mp hj).1,by simp [t j hj]⟩
  exact ⟨ratio G H x y A B f a b d s nd gx l r ac e u z nx dom,
    ratio H G y x B A (flip f) b a d s md hy r l bc g t (fun j hj i hi => z i hi j hj)
      ny (swapDom dom)⟩

#print axioms ratios
end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 1500000

theorem exactLine (G H : Simple) (x y : V) (f : Mat) (k d s : Nat)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (nm : x.length ≤ y.length)
    (big : threshold (d+1) s k ≤ x.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G (d+1) s x x) (hy : free H (d+1) s y y)
    (dom : Dom G H x y f k) (small : mass x y f < k*x.length)
    (w : mass x y f ≤ k*(x.length-d)+(y.length-x.length)) :
    ∃ a b, a+b=k ∧ 0<a ∧ 0<b ∧ (x.length < y.length → b=1) ∧
      d*b ≤ (s-1)*a ∧ d*a ≤ (s-1)*b := by
  have big1 : onset (d+1) s k ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) big
  have big2 : 4*errTerm d s+2 ≤ x.length := Nat.le_trans (Nat.le_max_right _ _) big
  have t : 16*(16*(d+1))*k ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) big1
  have l := Nat.mul_le_mul_left (16*(16*(d+1))) hk
  have nx : d < x.length := by omega
  obtain ⟨a,b,ma,mb,e,ex,_⟩ := compressGraph G H x y f k (d+1) s (by omega) hk nm big1 gx hy dom small
  have pb : 0<b := by
    have v := excess x _ a ma.1
    change a*x.length + _ ≤ mass x y f at v
    by_cases z : b=0
    · rw [show a=k by omega] at v; omega
    · omega
  have pa : 0<a := by
    have v := excess y _ b mb.1
    change b*y.length + _ ≤ mass y x (flip f) at v
    rw [← turn x y f] at v
    have g := Nat.mul_le_mul_left k nm
    by_cases z : a=0
    · rw [show b=k by omega] at v;omega
    · omega
  have b1 := Nat.mul_le_mul_right (y.length-x.length) pb
  have l1 : a*(x.length-d)+b*(y.length-d) = k*(x.length-d)+b*(y.length-x.length) := by
    rw [show y.length-d=(x.length-d)+(y.length-x.length) by omega,Nat.mul_add,← e,Nat.add_mul]
    omega
  have z : a*(x.length-d)+b*(y.length-d) ≤ mass x y f := by
    obtain ⟨a',b',ma',mb',_,_,q⟩ := weighted G H x y f k d s (by omega) hk nm big gx hy dom small
    have uniq {l : V} {g : Nat → Nat} {a b : Nat} (m : minimum l g a) (n : minimum l g b) : a=b := by
      obtain ⟨i,hi,u⟩ := m.2
      obtain ⟨j,hj,t⟩ := n.2
      exact Nat.le_antisymm (t ▸ m.1 j hj) (u ▸ n.1 i hi)
    rw [uniq ma ma',uniq mb mb']
    exact q
  refine ⟨a,b,e,pa,pb,?_,?_⟩
  · intro lt
    have h : b*(y.length-x.length) ≤ 1*(y.length-x.length) := by omega
    have t' := Nat.le_of_mul_le_mul_right h (by omega)
    omega
  have u : x.length = above x (row f y) a + (mins x (row f y) a).length := plen _ _
  have v : y.length = above y (row (flip f) x) b + (mins y (row (flip f) x) b).length := plen _ _
  rw [Nat.mul_assoc 16 (16*(d+1))] at t
  rw [Nat.mul_assoc 6 (16*(d+1))] at ex
  rw [← e] at dom
  apply ratios G H x y f a b d s nx (by omega) nd md gx hy ma mb pa pb (by omega) (by omega) dom
  omega

theorem unequalDefect (G H : Simple) (x y : V) (f : Mat) (k r s : Nat)
    (hr : 2 ≤ r) (hk : 2 ≤ k) (nm : x.length < y.length)
    (big : threshold r s k ≤ x.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G r s x x) (hy : free H r s y y)
    (dom : Dom G H x y f k) (strict : s-1 < (r-1)*(k-1)) :
    min (k*x.length) (k*(x.length-(r-1))+(y.length-x.length)+1) ≤ mass x y f := by
  cases r with
  | zero => omega
  | succ d =>
    simp only [Nat.succ_sub_one] at strict ⊢
    apply Classical.byContradiction
    intro fail
    obtain ⟨a,b,e,_,_,h,_,v⟩ := exactLine G H x y f k d s (by omega) hk (by omega) big nd md gx hy dom
      (by omega) (by omega)
    rw [h nm, Nat.mul_one, show a=k-1 by have := h nm; omega] at v
    omega

theorem oddDefect (G H : Simple) (x y : V) (f : Mat) (k r : Nat)
    (hr : 2 ≤ r) (hk : 2 ≤ k) (nm : x.length = y.length)
    (big : threshold r r k ≤ x.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G r r x x) (hy : free H r r y y)
    (dom : Dom G H x y f k) (odd : k%2=1) :
    k*(x.length-(r-1))+1 ≤ mass x y f := by
  cases r with
  | zero => omega
  | succ d =>
    simp only [Nat.succ_sub_one]
    apply Classical.byContradiction
    intro fail
    have nx : 16*(16*(d+1))*k ≤ x.length :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
    have g := Nat.mul_le_mul_left (16*(16*(d+1))) hk
    have l := Nat.mul_lt_mul_of_pos_left (show x.length-d < x.length by omega) (show 0<k by omega)
    obtain ⟨a,b,e,_,_,_,u,v⟩ := exactLine G H x y f k d (d+1) (by omega) hk (by omega)
      big nd md gx hy dom (by omega) (by omega)
    simp only [Nat.succ_sub_one] at u v
    have a1 := Nat.le_of_mul_le_mul_left u (by omega)
    have b1 := Nat.le_of_mul_le_mul_left v (by omega)
    omega
#print axioms exactLine
#print axioms oddDefect
#print axioms unequalDefect
end AMIG.Graph

namespace AMIG.Graph
set_option maxHeartbeats 1000000

def fan (n : Nat) : Simple where
  edge i j := decide (i≠j ∧ (i=0 ∨ j=0 ∨ i+j=n))
  sym i j := by
    have h : (i≠j ∧ (i=0 ∨ j=0 ∨ i+j=n)) ↔ (j≠i ∧ (j=0 ∨ i=0 ∨ j+i=n)) := by omega
    simp only [h]
  loop i := by simp

theorem fanFree (n : Nat) : free (fan n) 2 2 (List.range n) (List.range n) := by
  intro a b ha hb len p
  apply Classical.byContradiction
  intro fail
  have da := List.nodup_range.sublist ha
  have db := List.nodup_range.sublist hb
  match a,b with
  | [i,j], v::w::l =>
    have ij : i ≠ j := by simp at da; exact da
    have vw : v ≠ w := fun e => (List.nodup_cons.mp db).1 (by simp [e])
    have iv := p i (by simp) v (by simp)
    have iw := p i (by simp) w (by simp)
    have jv := p j (by simp) v (by simp)
    have jw := p j (by simp) w (by simp)
    simp only [fan,decide_eq_true_eq] at iv iw jv jw
    omega
  | [], _ => simp at len
  | [_], _ => simp at len
  | _::_::_::_, _ => simp at len
  | _, [] => simp at fail
  | _, [_] => simp at fail

def mark (a b c : Nat) : Mat :=
  fun i j => paint a b i j + (if i=0 then if j=0 then c else 0 else 0)

theorem markFlip (a b c : Nat) : flip (mark a b c) = mark b a c := by
  funext i j
  unfold flip mark paint
  split <;> split <;> simp_all

theorem fanGive (n i j a b c : Nat) (hn : 3≤n) (ho : n%2=1) (hj : j<n) :
    (if j=0 then (if i=0 then b else 0) else (if i=0 then c+b else a)) ≤
      horiz (fan n) (List.range n) (mark a b c) i j := by
  let l := (List.range n).filter ((fan n).edge j)
  change _ ≤ sum l (mark a b c i)
  by_cases e : j=0
  · have p := oneSum l (mark a b c i) 1 (by simp [l,fan,e];omega)
    by_cases t : i=0
    · simpa [mark,paint,t,e] using p
    · simp [t,e]
  have z : 0 ∈ l := by simp [l,fan,e];omega
  by_cases t : i=0
  · have v : n-j ∈ l := by simp [l,fan];omega
    have q : n-j ≠ 0 := by omega
    have p := twoSum l (mark a b c i) 0 (n-j) z v (Ne.symm q)
    simpa [mark,paint,t,e,q] using p
  · simpa [mark,paint,t,e] using oneSum l (mark a b c i) 0 z

theorem fanDom (n k : Nat) (hn : 3≤n) (ho : n%2=1) (hk : 2≤k) :
    Dom (fan n) (fan n) (List.range n) (List.range n) (mark (k/2) (k-k/2) (k%2)) k := by
  intro i hi j hj
  have h := fanGive n i j (k/2) (k-k/2) (k%2) hn ho (List.mem_range.mp hj)
  have v := fanGive n j i (k-k/2) (k/2) (k%2) hn ho (List.mem_range.mp hi)
  rw [markFlip]
  have u : mark (k/2) (k-k/2) (k%2) i j =
      (if i=0 then (if j=0 then k%2 else k-k/2) else (if j=0 then k/2 else 0)) := by
    by_cases a : i=0 <;> by_cases b : j=0 <;> simp [mark,paint,a,b]
  rw [u]
  by_cases a : i=0 <;> by_cases b : j=0 <;> simp only [a,b,↓reduceIte] at h v ⊢ <;> omega

theorem markCost (n m a b c : Nat) (hn : 0<n) (hm : 0<m) :
    mass (List.range n) (List.range m) (mark a b c) = a*(n-1)+b*(m-1)+c := by
  let g := fun i j : Nat => if i=0 then if j=0 then c else 0 else 0
  have q : mass (List.range n) (List.range m) g = c := by
    have t : mass (List.range n) (List.range m) g =
        sum (List.range n) (fun i => if i=0 then c else 0) := by
      apply eq
      intro i _
      by_cases e : i = 0 <;> simp [g,e,center _ c List.nodup_range,hm,con]
    rw [t,center _ c List.nodup_range,if_pos (List.mem_range.mpr hn)]
  rw [← rectCost n m a b hn hm]
  conv => rhs; rhs; rw [← q]
  unfold mass mark g
  simp only [add]

theorem oddOrderC4 (n k : Nat) (ho : n%2=1) (hk : 2≤k) (big : threshold 2 2 k ≤ n) :
    IsMinimum n n 2 2 k (k*(n-1)+k%2) := by
  have t : 16*(16*2)*k ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
  have hn : 3 ≤ n := by omega
  constructor
  · intro G H f gx hy dom
    by_cases p : k%2=1
    · have v := oddDefect G H (List.range n) (List.range n) f k 2 (by decide) hk rfl
        (by simpa using big) List.nodup_range List.nodup_range gx hy dom p
      simpa [p] using v
    · have v := lower G H (List.range n) (List.range n) f k 2 2 (by decide) hk
        (Nat.le_refl _) (by simpa using big) gx hy dom
      simp only [List.length_range, Nat.sub_self, Nat.add_zero] at v
      rw [show k%2=0 by omega,Nat.add_zero]
      exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.mul_le_mul_left k (Nat.sub_le n 1),Nat.le_refl _⟩) v
  · refine ⟨fan n,fan n,mark (k/2) (k-k/2) (k%2),fanFree n,fanFree n,fanDom n k hn ho hk,?_⟩
    rw [markCost _ _ _ _ _ (by omega) (by omega),← Nat.add_mul,show k/2+(k-k/2)=k by omega]

theorem earlySaturation (n m r s k : Nat) (hr : 2 ≤ r) (hs : r ≤ s) (hk : 2 ≤ k)
    (big : threshold r s k ≤ n) (nm : n<m) (strict : s-1 < (r-1)*(k-1))
    (gap : n+k*(r-1) ≤ m+1) : IsMinimum n m r s k (k*n) := by
  constructor
  · intro G H f gx hy dom
    have u := unequalDefect G H (List.range n) (List.range m) f k r s hr hk
      (by simpa using nm) (by simpa using big) List.nodup_range List.nodup_range gx hy dom strict
    simp only [List.length_range] at u
    rw [Nat.mul_sub k n (r-1)] at u
    omega
  · exact generalUpper n m r s k hr hs (by omega)
#print axioms oddOrderC4
#print axioms earlySaturation
end AMIG.Graph
