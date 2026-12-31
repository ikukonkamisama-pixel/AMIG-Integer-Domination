import Sidon
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AMIG.Graph
set_option maxHeartbeats 1500000

def baseCode (P i : Nat) := 2*P*i + (i*i)%P
def label (P h i : Nat) := 2*h*baseCode P i + i%h

theorem unpack {p a b c d : Nat} (hc : c<p) (hd : d<p)
    (e : p*a+c=p*b+d) : a=b ∧ c=d := by
  have h := congrArg (fun x => x%p) e
  dsimp at h
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd] at h
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (show p*a=p*b by omega), h⟩

theorem primePair (P i j k l : Nat) (hp : Nat.Prime P) (big : 2<P)
    (hi : i<P) (hk : k<P) (hl : l<P)
    (sumEq : i+j=k+l)
    (sqEq : (i*i)%P+(j*j)%P=(k*k)%P+(l*l)%P) : i=k ∨ i=l := by
  letI : Fact (Nat.Prime P) := ⟨hp⟩
  have z : (i : ZMod P) + j = k + l := by
    rw [← Nat.cast_add,← Nat.cast_add,sumEq]
  have v : (i : ZMod P)*i+j*j=k*k+l*l := by
    simp only [← Nat.cast_mul,← Nat.cast_add]
    rw [ZMod.natCast_eq_natCast_iff',Nat.add_mod,Nat.add_mod (k*k),sqEq]
  have two : (2 : ZMod P) ≠ 0 := by
    have b := ZMod.val_natCast_of_lt big
    intro h
    norm_num at b
    rw [h] at b
    simp at b
  have u : (2 : ZMod P)*(i-k)*(i-l)=0 := by
    calc
      _ = ((i : ZMod P)*i+j*j-(k*k+l*l)) +
          (i-j-(k+l)) * (i+j-(k+l)) := by ring
      _ = 0 := by rw [v,z]; simp
  have inj (x : Nat) (hx : x<P) (e : (i : ZMod P) = x) : i=x := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hx] at e
    exact e
  rcases mul_eq_zero.mp u with a|a
  · exact Or.inl (inj k hk (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left two)))
  · exact Or.inr (inj l hl (sub_eq_zero.mp a))

theorem labelBound (P h i : Nat) (hp : 2<P) (hh : 0<h) (hi : i<P) :
    label P h i < 4*h*(P*P) := by
  have a := Nat.mod_lt (i*i) (by omega : 0<P)
  have b := Nat.mod_lt i hh
  have t := Nat.mul_le_mul_left (2*P) (show i+1 ≤ P by omega)
  have q : baseCode P i + 1 ≤ 2*(P*P) := by unfold baseCode; nlinarith
  have w := Nat.mul_le_mul_left (2*h) q
  unfold label
  nlinarith

theorem labelSidon (P h u M : Nat) (hp : Nat.Prime P) (big : 2<P)
    (hh : 0<h) (cap : u<P) (space : 8*h*(P*P) ≤ M) :
    Sidon (label P h) u M := by
  intro i j k l hi hj hk hl e
  have low (a b : Nat) (x : a<u) (y : b<u) : label P h a + label P h b < M := by
    have f := labelBound P h a big hh (by omega)
    have g := labelBound P h b big hh (by omega)
    nlinarith
  rw [Nat.mod_eq_of_lt (low i j hi hj),Nat.mod_eq_of_lt (low k l hk hl)] at e
  have m (a b : Nat) : a%h+b%h<2*h := by
    have x := Nat.mod_lt a hh
    have y := Nat.mod_lt b hh
    omega
  have v := unpack (m i j) (m k l) (a:=baseCode P i + baseCode P j)
    (b:=baseCode P k + baseCode P l) (by unfold label at e; rw [Nat.mul_add,Nat.mul_add]; omega)
  have w (a b : Nat) : (a*a)%P+(b*b)%P<2*P := by
    have x := Nat.mod_lt (a*a) hp.pos
    have y := Nat.mod_lt (b*b) hp.pos
    omega
  have a := v.1
  unfold baseCode at a
  have b := unpack (w i j) (w k l) (a:=i+j) (b:=k+l) (by rw [Nat.mul_add,Nat.mul_add]; omega)
  exact primePair P i j k l hp big (by omega) (by omega) (by omega) b.1 b.2
