import Arithmetic
namespace AMIG.Graph
set_option maxHeartbeats 2500000
theorem balancedArithmetic (G H : Simple) (x y : V) (f : Mat) (a b d s : Nat)
    (nx : d < x.length) (ny : d < y.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G (d+1) s x x) (hy : free H (d+1) s y y)
    (ma : minimum x (row f y) a) (mb : minimum y (row (flip f) x) b)
    (pa : 0 < a) (pb : 0 < b)
    (la : 2*errTerm d s < (mins x (row f y) a).length)
    (lb : 2*errTerm d s < (mins y (row (flip f) x) b).length)
    (dom : Dom G H x y f (a+b))
    (w : mass x y f ≤ a*(x.length-d)+b*(y.length-d)) :
    0<d → s=d+1 → a=b ∧ Arithmetic d a (x.length-d) := by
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
  have one := ratio G H x y A B f a b d s nd gx l r ac e u z nx dom
  have two := ratio H G y x B A (flip f) b a d s md hy r l bc g t
    (fun j hj i hi => z i hi j hj) ny (swapDom dom)
  intro hd hs
  subst hs
  rw [Nat.succ_sub_one] at one two
  have ab : a=b := Nat.le_antisymm (Nat.le_of_mul_le_mul_left two hd) (Nat.le_of_mul_le_mul_left one hd)
  subst b
  have q := outerArithmetic G H x y A B f a d hd pa r (outerBound G x A d (d+1) nd gx l ac e) u z dom
  have len := splitSize G x A
  rw [show x.length-d=(outer G x A).length by omega]
  exact ⟨rfl,q⟩

theorem forceArithmetic (G H : Simple) (x y : V) (f : Mat) (k d s : Nat)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (nm : x.length ≤ y.length)
    (big : threshold (d+1) s k ≤ x.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G (d+1) s x x) (hy : free H (d+1) s y y)
    (dom : Dom G H x y f k) (small : mass x y f < k*x.length)
    (w : mass x y f ≤ k*(x.length-d)+(y.length-x.length)) :
    s=d+1 → k%2=0 ∧ Arithmetic d (k/2) (x.length-d) ∧ Arithmetic d (k/2) (y.length-d) := by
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
  have u : x.length = above x (row f y) a + (mins x (row f y) a).length := plen _ _
  have v : y.length = above y (row (flip f) x) b + (mins y (row (flip f) x) b).length := plen _ _
  rw [Nat.mul_assoc 16 (16*(d+1))] at t
  rw [Nat.mul_assoc 6 (16*(d+1))] at ex
  rw [← e] at dom
  intro hs
  obtain ⟨ab,q⟩ := balancedArithmetic G H x y f a b d s nx (by omega) nd md gx hy ma mb pa pb
    (by omega) (by omega) dom (by omega) (by omega) hs
  have dom2 := swapDom dom
  obtain ⟨_,q2⟩ := balancedArithmetic H G y x (flip f) b a d s (by omega) nx md nd hy gx mb ma pb pa
    (by omega) (by change 2*errTerm d s < (mins x (row f y) a).length; omega) dom2 (by rw [← turn x y f]; omega) (by omega) hs
  rw [show k/2=a by omega]
  rw [← ab] at q2
  exact ⟨by omega,q,q2⟩
#print axioms forceArithmetic
end AMIG.Graph
