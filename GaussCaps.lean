import Std
/-!
Finite Gauss survival probabilities. Every index n represents digit n+1.
Only exact rationals are used. See the companion note for the interpretation.
-/
namespace GaussCaps
set_option maxHeartbeats 600000

def UnitR (x : Rat) := 0 ≤ x ∧ x ≤ 1

def digit (n : Nat) : Rat := (n : Rat) + 1

theorem dpos (n : Nat) : 1 ≤ digit n := by
  have := Rat.natCast_nonneg (a := n)
  unfold digit
  grind

theorem ds (n : Nat) : digit (n+1) = digit n + 1 := by
  unfold digit
  grind

private theorem cross {x y a b : Rat} (ha : 0 < a) (hb : 0 < b)
    (h : x*b ≤ y*a) : x/a ≤ y/b := by
  have hx := Rat.div_mul_cancel (a:=x) (b:=a) (by grind)
  have hy := Rat.div_mul_cancel (a:=y) (b:=b) (by grind)
  apply Classical.byContradiction
  intro h'
  have hl := Rat.mul_lt_mul_of_pos_right (show y/b < x/a by grind) ha
  have hh := Rat.mul_lt_mul_of_pos_right hl hb
  have he := congrArg (fun z : Rat => z*a) hy
  rw [hx, Rat.mul_assoc, Rat.mul_comm a b, ← Rat.mul_assoc, hy] at hh
  grind

private theorem fraction {x y : Rat} (hy : 0 < y) (hx : 0 ≤ x) (h : x ≤ y) :
    UnitR (x/y) := by
  have lo : (0:Rat)/1 ≤ x/y := cross (by decide) hy (by grind)
  have hi : x/y ≤ (1:Rat)/1 := cross hy (by decide) (by grind)
  have h0 : (0:Rat)/1 = 0 := by decide +kernel
  have h1 : (1:Rat)/1 = 1 := by decide +kernel
  unfold UnitR
  grind

def step (n : Nat) (r : Rat) := 1 / (digit n + r)
def survive (n : Nat) (r : Rat) := digit n / (digit n + 1 + r)
-- Conditional probability of the largest allowed digit.
def last (n : Nat) (r : Rat) := (1+r) / (digit n * (digit n + r))

theorem step_mem (n : Nat) {r : Rat} (hr : UnitR r) : UnitR (step n r) := by
  have := dpos n
  unfold UnitR at hr
  exact fraction (by grind) (by grind) (by grind)

theorem survive_mem (n : Nat) {r : Rat} (hr : UnitR r) : UnitR (survive n r) := by
  have := dpos n
  unfold UnitR at hr
  exact fraction (by grind) (by grind) (by grind)

theorem last_mem (n : Nat) {r : Rat} (hr : UnitR r) : UnitR (last n r) := by
  have hd := dpos n
  unfold UnitR at hr
  have := Rat.mul_le_mul_of_nonneg_right hd (show 0 ≤ digit n + r by grind)
  exact fraction (by grind) (by grind) (by grind)

theorem last_mono (n : Nat) {r s : Rat} (hr : UnitR r) (hrs : r ≤ s) :
    last n r ≤ last n s := by
  have hd := dpos n
  unfold UnitR at hr
  have h := Rat.mul_le_mul_of_nonneg_right hd (show 0 ≤ s-r by grind)
  have h' := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ digit n by grind)
  have hp := Rat.mul_le_mul_of_nonneg_right hd (show 0 ≤ digit n + r by grind)
  have hq := Rat.mul_le_mul_of_nonneg_right hd (show 0 ≤ digit n + s by grind)
  exact cross (by grind) (by grind) (by grind)

def mix (p x y : Rat) := (1-p)*x+p*y

theorem mix_compare {p q x y z w : Rat} (hp : UnitR p) (hpq : p ≤ q)
    (hx : x ≤ z) (hy : y ≤ w) (hw : z ≤ w) :
    mix p x y ≤ mix q z w := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-p by grind [UnitR])
  have h2 := Rat.mul_le_mul_of_nonneg_left hy hp.1
  have h3 := Rat.mul_le_mul_of_nonneg_right hpq (show 0 ≤ w-z by grind)
  unfold mix
  grind

theorem mix_fixed {p x y z w : Rat} (hp : UnitR p) (hx : x ≤ z) (hy : y ≤ w) :
    mix p x y ≤ mix p z w := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-p by grind [UnitR])
  have h2 := Rat.mul_le_mul_of_nonneg_left hy hp.1
  unfold mix
  grind

def avg (r : Rat) (f : Rat → Rat) : Nat → Rat
  | 0 => f (step 0 r)
  | n+1 => mix (last (n+1) r) (avg r f n) (f (step (n+1) r))

theorem avg_le (n : Nat) {r : Rat} (hr : UnitR r) {f g : Rat → Rat}
    (h : ∀ t, UnitR t → f t ≤ g t) : avg r f n ≤ avg r g n := by
  induction n with
  | zero => exact h _ (step_mem 0 hr)
  | succ n ih => exact mix_fixed (last_mem _ hr) ih (h _ (step_mem _ hr))

theorem avg_scale (n : Nat) (r c : Rat) (f : Rat → Rat) :
    avg r (fun t => f t * c) n = avg r f n * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ih, mix]
    grind

def Decr (f : Rat → Rat) := ∀ r s, UnitR r → UnitR s → r ≤ s → f s ≤ f r

theorem avg_top (n : Nat) {r : Rat} (hr : UnitR r) {f : Rat → Rat} (hf : Decr f) :
    avg r f n ≤ f (step (n+1) r) := by
  have hd := dpos n
  have h := hf _ _ (step_mem (n+1) hr) (step_mem n hr)
    (by unfold step; rw [ds]; exact cross (by grind [UnitR]) (by grind [UnitR]) (by grind))
  cases n with
  | zero => exact h
  | succ n =>
    have ih := avg_top n hr hf
    have hm := mix_fixed (last_mem (n+1) hr) ih (show f (step (n+1) r) ≤ f (step (n+1) r) from Rat.le_refl)
    have he (p x : Rat) : mix p x x = x := by unfold mix; grind
    rw [he] at hm
    exact Rat.le_trans hm h

theorem avg_mono (n : Nat) {r s : Rat} (hr : UnitR r) (hs : UnitR s)
    (hrs : r ≤ s) {f : Rat → Rat} (hf : Decr f) : avg r f n ≤ avg s f n := by
  have h (i : Nat) : f (step i r) ≤ f (step i s) := by
    have := dpos i
    apply hf _ _ (step_mem _ hs) (step_mem _ hr)
    exact cross (by grind [UnitR]) (by grind [UnitR]) (by grind)
  induction n with
  | zero => exact h 0
  | succ n ih =>
    exact mix_compare (last_mem _ hr) (last_mono _ hr hrs) ih (h _) (avg_top n hs hf)

theorem survive_decr (n : Nat) : Decr (survive n) := by
  intro r s hr hs hrs
  have hd := dpos n
  have := Rat.mul_le_mul_of_nonneg_left hrs (show 0 ≤ digit n by grind)
  exact cross (by grind [UnitR]) (by grind [UnitR]) (by grind)

def beta (r : Rat) (a b : Nat) := avg r (survive b) a

theorem beta_mono (a b : Nat) {r s : Rat} (hr : UnitR r) (hs : UnitR s)
    (hrs : r ≤ s) : beta r a b ≤ beta s a b :=
  avg_mono a hr hs hrs (survive_decr b)

theorem beta_strict (a b : Nat) : beta 1 a b < survive b 0 := by
  have ha := dpos (a+1)
  have hb := dpos b
  have ht := avg_top a (r:=1) (by unfold UnitR; decide +kernel) (survive_decr b)
  have hp : 0 < step (a+1) 1 := by
    have h := (step_mem (a+1) (r:=1) (by unfold UnitR; decide +kernel)).1
    have he := Rat.div_mul_cancel (a:=1) (b:=digit (a+1)+1) (by grind)
    unfold step at *
    grind
  have d : 0 < digit b := by grind
  have hq := Rat.mul_pos d hp
  have hz := Rat.div_mul_cancel (a:=digit b) (b:=digit b+1+0) (by grind)
  have hy := Rat.div_mul_cancel (a:=digit b) (b:=digit b+1+step (a+1) 1) (by grind)
  suffices h : survive b (step (a+1) 1) < survive b 0 by
    unfold beta
    grind
  apply Classical.byContradiction
  intro h
  have hle : survive b 0 ≤ survive b (step (a+1) 1) := by grind
  unfold survive at hle
  have hm := Rat.mul_le_mul_of_nonneg_right hle (show 0 ≤ digit b+1+0 by grind)
  rw [hz] at hm
  have hn := Rat.mul_le_mul_of_nonneg_right hm (show 0 ≤ digit b+1+step (a+1) 1 by grind)
  rw [Rat.mul_assoc (digit b / _), Rat.mul_comm (digit b+1+0), ← Rat.mul_assoc, hy] at hn
  grind

def mass : List Nat → Rat → Rat
  | [], _ => 1
  | a :: l, r => survive a r * avg r (mass l) a

def factors (s : Rat) : Nat → List Nat → Rat
  | _, [] => 1
  | a, b :: l => beta s a b * factors s b l

theorem avg_one (a : Nat) (r : Rat) : avg r (fun _ => 1) a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [avg, ih, mix]; grind

theorem factors_nn (s : Rat) (hs : UnitR s) (a : Nat) (l : List Nat) :
    0 ≤ factors s a l := by
  induction l generalizing a with
  | nil => exact (show (0:Rat) ≤ 1 by decide)
  | cons b l ih =>
    apply Rat.mul_nonneg _ (ih b)
    have h := avg_le a hs (f:=fun _ => 1*0) (g:=survive b)
      (by intro r hr; have := (survive_mem b hr).1; grind)
    rw [avg_scale a s 0 (fun _ => 1)] at h
    unfold beta
    grind

theorem sandwich (a : Nat) (l : List Nat) {r : Rat} (hr : UnitR r) :
    survive a r * factors 0 a l ≤ mass (a::l) r ∧
    mass (a::l) r ≤ survive a r * factors 1 a l := by
  induction l generalizing r a with
  | nil =>
    simp only [mass, factors, avg_one]
    grind
  | cons b l ih =>
    have hz : UnitR 0 := by unfold UnitR; decide +kernel
    have ho : UnitR 1 := by unfold UnitR; decide +kernel
    have lo := avg_le a hr (f:=fun t => survive b t * factors 0 b l)
      (g:=mass (b::l)) (fun t ht => (ih b ht).1)
    have hi := avg_le a hr (g:=fun t => survive b t * factors 1 b l)
      (f:=mass (b::l)) (fun t ht => (ih b ht).2)
    rw [avg_scale a r _ (survive b)] at lo hi
    have l1 := Rat.mul_le_mul_of_nonneg_right (beta_mono a b hz hr hr.1) (factors_nn 0 hz b l)
    have u1 := Rat.mul_le_mul_of_nonneg_right (beta_mono a b hr ho hr.2) (factors_nn 1 ho b l)
    exact ⟨Rat.mul_le_mul_of_nonneg_left (Rat.le_trans l1 lo) (survive_mem a hr).1,
           Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hi u1) (survive_mem a hr).1⟩

/-- Unconditional mass of one branch. -/
def branch (n : Nat) (r : Rat) : Rat :=
  (1+r) / ((digit n+r)*(digit n+1+r))

def transfer (r : Rat) (f : Rat → Rat) : Nat → Rat
  | 0 => branch 0 r * f (step 0 r)
  | n+1 => transfer r f n + branch (n+1) r * f (step (n+1) r)

private theorem cancel (x y z : Rat) (hz : 0 < z) (h : x*z = y*z) : x = y := by
  have he : (x-y)*z = 0 := by grind
  rw [Rat.mul_eq_zero] at he
  grind

private theorem split_right (n : Nat) {r : Rat} (hr : UnitR r) :
    survive n r * last n r = branch n r := by
  have hd := dpos n
  have hu : 0 < digit n+r := by grind [UnitR]
  have hv : 0 < digit n+1+r := by grind
  have hm := Rat.mul_pos (show 0 < digit n by grind) hu
  have hp := Rat.mul_pos hu hv
  unfold survive last branch
  apply cancel _ _ _ hp
  rw [Rat.div_mul_cancel (by grind : (digit n+r)*(digit n+1+r) ≠ 0)]
  have ha := Rat.div_mul_cancel (a:=digit n) (b:=digit n+1+r) (by grind)
  have hb := Rat.div_mul_cancel (a:=1+r) (b:=digit n*(digit n+r)) (by grind)
  calc
    _ = (digit n / (digit n+1+r) * (digit n+1+r)) *
        ((1+r) / (digit n*(digit n+r))) * (digit n+r) := by grind
    _ = _ := by rw [ha, Rat.mul_comm (digit n), Rat.mul_assoc, hb]

private theorem split_left (n : Nat) {r : Rat} (hr : UnitR r) :
    survive (n+1) r - branch (n+1) r = survive n r := by
  have hd := dpos n
  have hu : 0 < digit n+1+r := by grind [UnitR]
  have hv : 0 < digit n+1+1+r := by grind
  have hp := Rat.mul_pos hu hv
  unfold survive branch
  rw [ds]
  apply cancel _ _ _ hp
  rw [show ∀ (x y z : Rat), (x-y)*z=x*z-y*z by intros; grind, Rat.div_mul_cancel (by grind : (digit n+1+r)*(digit n+1+1+r) ≠ 0)]
  rw [← Rat.mul_assoc (digit n / _), Rat.div_mul_cancel (by grind : digit n+1+r ≠ 0)]
  rw [Rat.mul_comm (digit n+1+r), ← Rat.mul_assoc, Rat.div_mul_cancel (by grind : digit n+1+1+r ≠ 0)]
  grind

theorem transfer_eq (n : Nat) (f : Rat → Rat) {r : Rat} (hr : UnitR r) :
    survive n r * avg r f n = transfer r f n := by
  induction n with
  | zero =>
    have h := split_right 0 hr
    have he : last 0 r = 1 := by
      have hd : digit 0 = 1 := by decide +kernel
      unfold last
      rw [hd, Rat.one_mul]
      apply cancel _ _ (1+r) (by grind [UnitR])
      rw [Rat.div_mul_cancel (by grind [UnitR] : 1+r ≠ 0), Rat.one_mul]
    rw [he, Rat.mul_one] at h
    rw [avg, transfer, h]
  | succ n ih =>
    have hd := split_right (n+1) hr
    have he := split_left n hr
    rw [avg, transfer, ← ih]
    unfold mix
    rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, hd, show ∀ (x y z : Rat), x*(y-z)=x*y-x*z by intros; grind, Rat.mul_one, hd, he]

theorem mass_cons (a : Nat) (l : List Nat) {r : Rat} (hr : UnitR r) :
    mass (a::l) r = transfer r (mass l) a := transfer_eq _ _ hr

theorem fixed_cap (a n : Nat) :
    survive a 0 * (beta 0 a a)^n ≤ mass (List.replicate (n+1) a) 0 ∧
    mass (List.replicate (n+1) a) 0 ≤ survive a 0 * (beta 1 a a)^n := by
  have hpow (s : Rat) (m : Nat) : factors s a (List.replicate m a) = (beta s a a)^m := by
    induction m with
    | zero => simp [factors]
    | succ m ih =>
      rw [List.replicate_succ, factors, ih, Rat.pow_succ, Rat.mul_comm]
  rw [List.replicate_succ, ← hpow, ← hpow]
  exact sandwich _ _ (by unfold UnitR; decide +kernel)

-- Public cap 2 is encoded by index 1.
example : beta 0 1 1 = 29/56 := by decide +kernel
example : beta 1 1 1 = 61/105 := by decide +kernel

theorem mass_pair (a b : Nat) (r : Rat) :
    mass [a,b] r = survive a r * beta r a b := by
  have h : mass [b] = survive b := by
    funext t
    simp only [mass, avg_one, Rat.mul_one]
  rw [mass, h]
  rfl

/-- The first adjacent pair can be treated exactly. -/
theorem refined (a b : Nat) (l : List Nat) {r : Rat} (hr : UnitR r) :
    mass [a,b] r * factors 0 b l ≤ mass (a::b::l) r ∧
    mass (a::b::l) r ≤ mass [a,b] r * factors 1 b l := by
  have lo := avg_le a hr (f:=fun t => survive b t * factors 0 b l)
    (g:=mass (b::l)) (fun t ht => (sandwich b l ht).1)
  have hi := avg_le a hr (g:=fun t => survive b t * factors 1 b l)
    (f:=mass (b::l)) (fun t ht => (sandwich b l ht).2)
  rw [avg_scale a r _ (survive b)] at lo hi
  rw [mass_pair, Rat.mul_assoc, Rat.mul_assoc (survive a r) (beta r a b) (factors 1 b l)]
  exact ⟨Rat.mul_le_mul_of_nonneg_left lo (survive_mem a hr).1,
         Rat.mul_le_mul_of_nonneg_left hi (survive_mem a hr).1⟩

#print axioms mass_cons
#print axioms beta_mono
#print axioms beta_strict
#print axioms sandwich
#print axioms fixed_cap
#print axioms mass_pair
#print axioms refined
end GaussCaps
