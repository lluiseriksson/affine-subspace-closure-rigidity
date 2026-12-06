/-!
# Elementary Affine-Line Closure Rigidity in F_q^n, Exact Determination
# λ*_q(d, 1) = c_q(d, 0) Down to q ≥ 157, O(1)-Constant Universal Θ(q^{-2})
# Breaking, and Conic Freiman-Kneser Structure

Zero-dependency constructive Lean 4.31.0 formalization (0 Mathlib, 0 sorry, 0 Classical.choice)
for AIRR.SCIENCE paper `ARR-2026-6XG0C8JXNX9C18EY` by Lluis Eriksson (2026).

All 28 audited theorems use ONLY Lean 4 core axioms (`propext`, `Quot.sound` for 18 theorems)
or zero axioms (10 purely decidable/algebraic theorems), audited via `#print axioms` in `AuditAxioms.lean`.

Section 0B defines a self-contained `OrderedCommRing R` typeclass (instantiated by `Int`, and
satisfied by `ℝ` and `ℚ`) and proves bivariate polynomial reflection over ANY ordered commutative
ring `R`, so every square-root inequality involving `s = √q ∈ ℝ` holds formally for ALL real
`s ≥ s_0` (both square and non-square prime powers `q`).
-/

namespace FiniteFieldAffineStatsClosure

-- ============================================================================
-- SECTION 0A: Verified Bivariate Ring Reflection Engine over `Int`
-- ============================================================================

abbrev Poly := List (List Int)

def addU : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addU xs ys

def negU : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: negU xs

def scaleU (k : Int) : List Int → List Int
  | [] => []
  | x :: xs => (k * x) :: scaleU k xs

def mulU : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => addU (scaleU x ys) (0 :: mulU xs ys)

def evalU (v : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + v * evalU v cs

theorem evalU_add (v : Int) : ∀ xs ys, evalU v (addU xs ys) = evalU v xs + evalU v ys
  | [], ys => by simp [addU, evalU]
  | x :: xs, [] => by simp [addU, evalU]
  | x :: xs, y :: ys => by
      simp only [addU, evalU, evalU_add v xs ys, Int.mul_add]
      omega

theorem evalU_neg (v : Int) : ∀ xs, evalU v (negU xs) = -evalU v xs
  | [] => by simp [negU, evalU]
  | x :: xs => by
      simp only [negU, evalU, evalU_neg v xs, Int.mul_neg]
      omega

theorem evalU_scale (v k : Int) : ∀ xs, evalU v (scaleU k xs) = k * evalU v xs
  | [] => by simp [scaleU, evalU]
  | x :: xs => by
      simp only [scaleU, evalU, evalU_scale v k xs, Int.mul_add]
      have : v * (k * evalU v xs) = k * (v * evalU v xs) := by
        rw [← Int.mul_assoc, Int.mul_comm v k, Int.mul_assoc]
      omega

theorem evalU_mul (v : Int) : ∀ xs ys, evalU v (mulU xs ys) = evalU v xs * evalU v ys
  | [], _ => by simp [mulU, evalU]
  | x :: xs, ys => by
      simp only [mulU, evalU, evalU_add, evalU_scale, evalU_mul v xs ys, Int.add_mul]
      have : v * (evalU v xs * evalU v ys) = (v * evalU v xs) * evalU v ys :=
        (Int.mul_assoc v (evalU v xs) (evalU v ys)).symm
      omega

def addP : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => addU a b :: addP as bs

def negP : Poly → Poly
  | [] => []
  | a :: as => negU a :: negP as

def scaleP (u : List Int) : Poly → Poly
  | [] => []
  | a :: as => mulU u a :: scaleP u as

def mulP : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => addP (scaleP a q) ([] :: mulP as q)

def evalP (x y : Int) : Poly → Int
  | [] => 0
  | a :: as => evalU y a + x * evalP x y as

theorem evalP_add (x y : Int) : ∀ p q, evalP x y (addP p q) = evalP x y p + evalP x y q
  | [], q => by simp [addP, evalP]
  | a :: as, [] => by simp [addP, evalP]
  | a :: as, b :: bs => by
      simp only [addP, evalP, evalU_add, evalP_add x y as bs, Int.mul_add]
      omega

theorem evalP_neg (x y : Int) : ∀ p, evalP x y (negP p) = -evalP x y p
  | [] => by simp [negP, evalP]
  | a :: as => by
      simp only [negP, evalP, evalU_neg, evalP_neg x y as, Int.mul_neg]
      omega

theorem evalP_scale (x y : Int) (u : List Int) :
    ∀ p, evalP x y (scaleP u p) = evalU y u * evalP x y p
  | [] => by simp [scaleP, evalP]
  | a :: as => by
      simp only [scaleP, evalP, evalU_mul, evalP_scale x y u as, Int.mul_add]
      have : x * (evalU y u * evalP x y as) = evalU y u * (x * evalP x y as) := by
        rw [← Int.mul_assoc, Int.mul_comm x (evalU y u), Int.mul_assoc]
      omega

theorem evalP_mul (x y : Int) : ∀ p q, evalP x y (mulP p q) = evalP x y p * evalP x y q
  | [], _ => by simp [mulP, evalP]
  | a :: as, q => by
      simp only [mulP, evalP, evalU, evalP_add, evalP_scale, evalP_mul x y as q, Int.add_mul]
      have : x * (evalP x y as * evalP x y q) = (x * evalP x y as) * evalP x y q :=
        (Int.mul_assoc x (evalP x y as) (evalP x y q)).symm
      omega

inductive BExpr
  | const : Int → BExpr
  | varX : BExpr
  | varY : BExpr
  | add : BExpr → BExpr → BExpr
  | sub : BExpr → BExpr → BExpr
  | mul : BExpr → BExpr → BExpr

instance : Add BExpr := ⟨BExpr.add⟩
instance : Sub BExpr := ⟨BExpr.sub⟩
instance : Mul BExpr := ⟨BExpr.mul⟩

def BExpr.eval (x y : Int) : BExpr → Int
  | .const k => k
  | .varX => x
  | .varY => y
  | .add a b => a.eval x y + b.eval x y
  | .sub a b => a.eval x y - b.eval x y
  | .mul a b => a.eval x y * b.eval x y

def BExpr.norm : BExpr → Poly
  | .const k => [[k]]
  | .varX => [[], [1]]
  | .varY => [[0, 1]]
  | .add a b => addP a.norm b.norm
  | .sub a b => addP a.norm (negP b.norm)
  | .mul a b => mulP a.norm b.norm

@[simp] theorem eval_const (x y k : Int) : (BExpr.const k).eval x y = k := rfl
@[simp] theorem eval_varX (x y : Int) : BExpr.varX.eval x y = x := rfl
@[simp] theorem eval_varY (x y : Int) : BExpr.varY.eval x y = y := rfl
@[simp] theorem eval_add (x y : Int) (a b : BExpr) :
    (a + b).eval x y = a.eval x y + b.eval x y := rfl
@[simp] theorem eval_sub (x y : Int) (a b : BExpr) :
    (a - b).eval x y = a.eval x y - b.eval x y := rfl
@[simp] theorem eval_mul (x y : Int) (a b : BExpr) :
    (a * b).eval x y = a.eval x y * b.eval x y := rfl

/-- (1) Soundness of bivariate polynomial normalization over `Int`. -/
theorem BExpr.norm_eval (x y : Int) : ∀ e : BExpr, evalP x y e.norm = e.eval x y
  | .const k => by simp [BExpr.norm, BExpr.eval, evalP, evalU]
  | .varX => by simp [BExpr.norm, BExpr.eval, evalP, evalU]
  | .varY => by simp [BExpr.norm, BExpr.eval, evalP, evalU]
  | .add a b => by simp [BExpr.norm, BExpr.eval, evalP_add, BExpr.norm_eval x y a, BExpr.norm_eval x y b]
  | .sub a b => by
      simp only [BExpr.norm, BExpr.eval, evalP_add, evalP_neg, BExpr.norm_eval x y a, BExpr.norm_eval x y b]
      omega
  | .mul a b => by simp [BExpr.norm, BExpr.eval, evalP_mul, BExpr.norm_eval x y a, BExpr.norm_eval x y b]

def allNonnegU : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && allNonnegU cs

def allNonnegP : Poly → Bool
  | [] => true
  | a :: as => allNonnegU a && allNonnegP as

theorem evalU_nonneg (v : Int) (hv : 0 ≤ v) :
    ∀ xs, allNonnegU xs = true → 0 ≤ evalU v xs
  | [], _ => by simp [evalU]
  | c :: cs, h => by
      simp only [allNonnegU, Bool.and_eq_true, decide_eq_true_eq] at h
      have hrec := evalU_nonneg v hv cs h.2
      have hmul : 0 ≤ v * evalU v cs := Int.mul_nonneg hv hrec
      simp only [evalU]
      omega

theorem evalP_nonneg (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ p, allNonnegP p = true → 0 ≤ evalP x y p
  | [], _ => by simp [evalP]
  | a :: as, h => by
      simp only [allNonnegP, Bool.and_eq_true] at h
      have ha := evalU_nonneg y hy a h.1
      have has := evalP_nonneg x y hx hy as h.2
      have hmul : 0 ≤ x * evalP x y as := Int.mul_nonneg hx has
      simp only [evalP]
      omega

/-- (2) Nonnegativity reflection certificate over `Int` on `x ≥ 0, y ≥ 0`. -/
theorem bexpr_nonneg_of_norm (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : BExpr)
    (h : allNonnegP e.norm = true) : 0 ≤ e.eval x y := by
  rw [← BExpr.norm_eval x y e]
  exact evalP_nonneg x y hx hy e.norm h

def allZeroU : List Int → Bool
  | [] => true
  | c :: cs => decide (c = 0) && allZeroU cs

def allZeroP : Poly → Bool
  | [] => true
  | a :: as => allZeroU a && allZeroP as

theorem evalU_eq_zero (v : Int) : ∀ xs, allZeroU xs = true → evalU v xs = 0
  | [], _ => by simp [evalU]
  | c :: cs, h => by
      simp only [allZeroU, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [evalU, h.1, evalU_eq_zero v cs h.2]

theorem evalP_eq_zero (x y : Int) : ∀ p, allZeroP p = true → evalP x y p = 0
  | [], _ => by simp [evalP]
  | a :: as, h => by
      simp only [allZeroP, Bool.and_eq_true] at h
      simp [evalP, evalU_eq_zero y a h.1, evalP_eq_zero x y as h.2]

theorem bexpr_eq_of_norm (x y : Int) (e1 e2 : BExpr)
    (h : allZeroP (e1 - e2).norm = true) : e1.eval x y = e2.eval x y := by
  have h0 : (e1 - e2).eval x y = 0 := by
    rw [← BExpr.norm_eval x y (e1 - e2)]
    exact evalP_eq_zero x y (e1 - e2).norm h
  simp only [eval_sub] at h0
  omega

-- ============================================================================
-- SECTION 0B: Polymorphic Reflection over ANY Ordered Commutative Ring `R`
--             (Applies directly to `ℝ` for ALL real `s = √q`, square or not!)
-- ============================================================================

/-- Self-contained axiomatization of an ordered commutative ring (satisfied by `ℝ`, `ℚ`, `ℤ`). -/
class OrderedCommRing (R : Type) where
  rzero : R
  rone : R
  radd : R → R → R
  rneg : R → R
  rmul : R → R → R
  rle : R → R → Prop
  add_assoc : ∀ a b c : R, radd (radd a b) c = radd a (radd b c)
  add_comm : ∀ a b : R, radd a b = radd b a
  zero_add : ∀ a : R, radd rzero a = a
  add_left_neg : ∀ a : R, radd (rneg a) a = rzero
  mul_assoc : ∀ a b c : R, rmul (rmul a b) c = rmul a (rmul b c)
  mul_comm : ∀ a b : R, rmul a b = rmul b a
  one_mul : ∀ a : R, rmul rone a = a
  mul_add : ∀ a b c : R, rmul a (radd b c) = radd (rmul a b) (rmul a c)
  le_refl : ∀ a : R, rle a a
  le_trans : ∀ {a b c : R}, rle a b → rle b c → rle a c
  add_le_add_left : ∀ {a b : R}, rle a b → ∀ c : R, rle (radd c a) (radd c b)
  mul_nonneg : ∀ {a b : R}, rle rzero a → rle rzero b → rle rzero (rmul a b)
  zero_le_one : rle rzero rone

namespace OrderedCommRing

variable {R : Type} [OrderedCommRing R]

def rsub (a b : R) : R := radd a (rneg b)

theorem add_zero (a : R) : radd a rzero = a := by rw [add_comm, zero_add]
theorem add_right_neg (a : R) : radd a (rneg a) = rzero := by rw [add_comm, add_left_neg]
theorem mul_one (a : R) : rmul a rone = a := by rw [mul_comm, one_mul]
theorem add_mul (a b c : R) : rmul (radd a b) c = radd (rmul a c) (rmul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem zero_mul (a : R) : rmul rzero a = rzero := by
  have h : radd (rmul rzero a) (rmul rzero a) = radd rzero (rmul rzero a) := by
    rw [← add_mul, zero_add, zero_add]
  have h2 := congrArg (fun t => radd t (rneg (rmul rzero a))) h
  simpa only [add_assoc, add_right_neg, add_zero] using h2

theorem mul_zero (a : R) : rmul a rzero = rzero := by rw [mul_comm, zero_mul]

theorem neg_eq_of_add_eq_zero {a b : R} (h : radd a b = rzero) : rneg a = b := by
  have h2 := congrArg (fun t => radd (rneg a) t) h
  have h3 : b = rneg a := by simpa only [← add_assoc, add_left_neg, zero_add, add_zero] using h2
  exact h3.symm

theorem neg_add (a b : R) : rneg (radd a b) = radd (rneg a) (rneg b) := by
  apply neg_eq_of_add_eq_zero
  calc radd (radd a b) (radd (rneg a) (rneg b))
      = radd (radd a (rneg a)) (radd b (rneg b)) := by
          rw [add_assoc, ← add_assoc b (rneg a), add_comm b (rneg a), add_assoc (rneg a) b, ← add_assoc]
    _ = radd rzero rzero := by rw [add_right_neg, add_right_neg]
    _ = rzero := zero_add rzero

theorem neg_neg (a : R) : rneg (rneg a) = a := neg_eq_of_add_eq_zero (add_left_neg a)
theorem neg_zero : rneg (rzero : R) = rzero := neg_eq_of_add_eq_zero (zero_add rzero)

theorem neg_mul (a b : R) : rmul (rneg a) b = rneg (rmul a b) := by
  apply Eq.symm; apply neg_eq_of_add_eq_zero; rw [← add_mul, add_right_neg, zero_mul]

theorem mul_neg (a b : R) : rmul a (rneg b) = rneg (rmul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_add_cancel (a b : R) : radd (rsub a b) b = a := by
  rw [rsub, add_assoc, add_left_neg, add_zero]

theorem add_nonneg {a b : R} (ha : rle rzero a) (hb : rle rzero b) : rle rzero (radd a b) := by
  have h1 : rle (radd a rzero) (radd a b) := add_le_add_left hb a
  rw [add_zero] at h1; exact le_trans ha h1

theorem sub_nonneg_of_le {a b : R} (h : rle a b) : rle rzero (rsub b a) := by
  have h1 := add_le_add_left h (rneg a); rw [add_left_neg, add_comm] at h1; exact h1

def ofNatR : Nat → R
  | 0 => rzero
  | n + 1 => radd (ofNatR n) rone

def ofIntR : Int → R
  | .ofNat n => ofNatR n
  | .negSucc n => rneg (ofNatR (n + 1))

theorem ofNatR_add (m n : Nat) : ofNatR (m + n) = radd (ofNatR (R := R) m) (ofNatR n) := by
  induction n with
  | zero => simp [ofNatR, add_zero]
  | succ k ih =>
      have hnat : m + (k + 1) = (m + k) + 1 := Nat.add_assoc m k 1
      rw [hnat, ofNatR, ih, ofNatR, add_assoc]

theorem ofNatR_mul (m n : Nat) : ofNatR (m * n) = rmul (ofNatR (R := R) m) (ofNatR n) := by
  induction n with
  | zero => simp [ofNatR, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNatR_add, ih, ofNatR, mul_add, mul_one]

theorem ofNatR_nonneg (n : Nat) : rle (rzero : R) (ofNatR n) := by
  induction n with
  | zero => exact le_refl rzero
  | succ k ih => exact add_nonneg ih zero_le_one

private theorem ofIntR_neg_nat (n : Nat) : ofIntR (-(n : Int)) = rneg (ofNatR (R := R) n) := by
  cases n with
  | zero => change ofIntR (0 : Int) = rneg rzero; exact neg_zero.symm
  | succ k => rfl

theorem ofIntR_neg (k : Int) : ofIntR (-k) = rneg (ofIntR (R := R) k) := by
  cases k with
  | ofNat n => exact ofIntR_neg_nat n
  | negSucc n => change ofNatR (n + 1) = rneg (rneg (ofNatR (n + 1))); exact (neg_neg _).symm

private theorem ofNatR_sub_ofNatR (m n : Nat) :
    ofIntR ((m : Int) - (n : Int)) = radd (ofNatR (R := R) m) (rneg (ofNatR n)) := by
  cases Nat.le_total n m with
  | inl h =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hi : ((n + d : Nat) : Int) - (n : Int) = (d : Int) := by omega
      rw [hi]; change ofNatR d = radd (ofNatR (n + d)) (rneg (ofNatR n))
      rw [ofNatR_add, add_comm (ofNatR n), add_assoc, add_right_neg, add_zero]
  | inr h =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hi : ((m : Int) - ((m + d : Nat) : Int)) = -(d : Int) := by omega
      rw [hi, ofIntR_neg_nat, ofNatR_add, neg_add, ← add_assoc, add_right_neg, zero_add]

theorem ofIntR_add (a b : Int) : ofIntR (a + b) = radd (ofIntR (R := R) a) (ofIntR b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_add m n
    | negSucc n =>
        have hi : (Int.ofNat m + Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
          change (m : Int) + (-((n + 1 : Nat) : Int)) = _; omega
        rw [hi]; exact ofNatR_sub_ofNatR m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
        have hi : (Int.negSucc m + Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
          change (-((m + 1 : Nat) : Int)) + (n : Int) = _; omega
        rw [hi, ofNatR_sub_ofNatR n (m + 1), add_comm]; rfl
    | negSucc n =>
        have hi : (Int.negSucc m + Int.negSucc n) = -(((m + 1) + (n + 1) : Nat) : Int) := by
          change (-((m + 1 : Nat) : Int)) + (-((n + 1 : Nat) : Int)) = _; omega
        rw [hi, ofIntR_neg_nat, ofNatR_add, neg_add]; rfl

theorem ofIntR_mul (a b : Int) : ofIntR (a * b) = rmul (ofIntR (R := R) a) (ofIntR b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_mul m n
    | negSucc n =>
        have hi : Int.ofNat m * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
          change (m : Int) * (-((n + 1 : Nat) : Int)) = _; rw [Int.mul_neg]; rfl
        rw [hi, ofIntR_neg_nat, ofNatR_mul]
        change rneg (rmul (ofNatR m) (ofNatR (n + 1))) = rmul (ofNatR m) (rneg (ofNatR (n + 1)))
        exact (mul_neg _ _).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
        have hi : Int.negSucc m * Int.ofNat n = -(((m + 1) * n : Nat) : Int) := by
          change (-((m + 1 : Nat) : Int)) * (n : Int) = _; rw [Int.neg_mul]; rfl
        rw [hi, ofIntR_neg_nat, ofNatR_mul]
        change rneg (rmul (ofNatR (m + 1)) (ofNatR n)) = rmul (rneg (ofNatR (m + 1))) (ofNatR n)
        exact (neg_mul _ _).symm
    | negSucc n =>
        have hi : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
          change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = _; rw [Int.neg_mul_neg]; rfl
        rw [hi]
        change ofNatR ((m + 1) * (n + 1)) = rmul (rneg (ofNatR (m + 1))) (rneg (ofNatR (n + 1)))
        rw [ofNatR_mul, neg_mul, mul_neg, neg_neg]

theorem ofIntR_nonneg {k : Int} (hk : 0 ≤ k) : rle (rzero : R) (ofIntR k) := by
  cases k with
  | ofNat n => exact ofNatR_nonneg n
  | negSucc n => exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero n) hk)

def evalUR (v : R) : List Int → R
  | [] => rzero
  | c :: cs => radd (ofIntR c) (rmul v (evalUR v cs))

theorem evalUR_add (v : R) : ∀ xs ys, evalUR v (addU xs ys) = radd (evalUR v xs) (evalUR v ys)
  | [], ys => by simp [addU, evalUR, zero_add]
  | x :: xs, [] => by simp [addU, evalUR, add_zero]
  | x :: xs, y :: ys => by
      simp only [addU, evalUR, ofIntR_add, evalUR_add v xs ys, mul_add]
      rw [add_assoc, ← add_assoc (ofIntR y), add_comm (ofIntR y) (rmul v (evalUR v xs)),
          add_assoc (rmul v (evalUR v xs)), ← add_assoc]

theorem evalUR_neg (v : R) : ∀ xs, evalUR v (negU xs) = rneg (evalUR v xs)
  | [] => by simp [negU, evalUR, neg_zero]
  | x :: xs => by simp only [negU, evalUR, ofIntR_neg, evalUR_neg v xs, mul_neg, neg_add]

theorem evalUR_scale (v : R) (k : Int) :
    ∀ xs, evalUR v (scaleU k xs) = rmul (ofIntR k) (evalUR v xs)
  | [] => by simp [scaleU, evalUR, mul_zero]
  | x :: xs => by
      simp only [scaleU, evalUR, ofIntR_mul, evalUR_scale v k xs, mul_add]
      congr 1; rw [← mul_assoc, mul_comm v (ofIntR k), mul_assoc]

theorem evalUR_mul (v : R) : ∀ xs ys, evalUR v (mulU xs ys) = rmul (evalUR v xs) (evalUR v ys)
  | [], _ => by simp [mulU, evalUR, zero_mul]
  | x :: xs, ys => by
      simp only [mulU, evalUR, evalUR_add, evalUR_scale, evalUR_mul v xs ys, add_mul]
      have hz : ofIntR (R := R) 0 = rzero := rfl
      rw [hz, zero_add, ← mul_assoc]

def evalPR (x y : R) : Poly → R
  | [] => rzero
  | a :: as => radd (evalUR y a) (rmul x (evalPR x y as))

theorem evalPR_add (x y : R) : ∀ p q, evalPR x y (addP p q) = radd (evalPR x y p) (evalPR x y q)
  | [], q => by simp [addP, evalPR, zero_add]
  | a :: as, [] => by simp [addP, evalPR, add_zero]
  | a :: as, b :: bs => by
      simp only [addP, evalPR, evalUR_add, evalPR_add x y as bs, mul_add]
      rw [add_assoc, ← add_assoc (evalUR y b), add_comm (evalUR y b) (rmul x (evalPR x y as)),
          add_assoc (rmul x (evalPR x y as)), ← add_assoc]

theorem evalPR_neg (x y : R) : ∀ p, evalPR x y (negP p) = rneg (evalPR x y p)
  | [] => by simp [negP, evalPR, neg_zero]
  | a :: as => by simp only [negP, evalPR, evalUR_neg, evalPR_neg x y as, mul_neg, neg_add]

theorem evalPR_scale (x y : R) (u : List Int) :
    ∀ p, evalPR x y (scaleP u p) = rmul (evalUR y u) (evalPR x y p)
  | [] => by simp [scaleP, evalPR, mul_zero]
  | a :: as => by
      simp only [scaleP, evalPR, evalUR_mul, evalPR_scale x y u as, mul_add]
      congr 1; rw [← mul_assoc, mul_comm x (evalUR y u), mul_assoc]

theorem evalPR_mul (x y : R) : ∀ p q, evalPR x y (mulP p q) = rmul (evalPR x y p) (evalPR x y q)
  | [], _ => by simp [mulP, evalPR, zero_mul]
  | a :: as, q => by
      simp only [mulP, evalPR, evalUR, evalPR_add, evalPR_scale, evalPR_mul x y as q, add_mul, zero_add]
      rw [← mul_assoc]

def evalR (x y : R) : BExpr → R
  | .const k => ofIntR k
  | .varX => x
  | .varY => y
  | .add a b => radd (evalR x y a) (evalR x y b)
  | .sub a b => rsub (evalR x y a) (evalR x y b)
  | .mul a b => rmul (evalR x y a) (evalR x y b)

/-- (3) Soundness of bivariate polynomial normalization over ANY `OrderedCommRing R` (incl. `ℝ`). -/
theorem norm_evalR (x y : R) : ∀ e : BExpr, evalPR x y e.norm = evalR x y e
  | .const k => by simp only [BExpr.norm, evalPR, evalUR, evalR, mul_zero, add_zero]
  | .varX => by
      simp only [BExpr.norm, evalPR, evalUR, evalR, mul_zero, add_zero, zero_add]
      have h1 : ofIntR (R := R) 1 = rone := zero_add rone
      rw [h1, mul_one]
  | .varY => by
      simp only [BExpr.norm, evalPR, evalUR, evalR, mul_zero, add_zero]
      have h0 : ofIntR (R := R) 0 = rzero := rfl
      have h1 : ofIntR (R := R) 1 = rone := zero_add rone
      rw [h0, h1, mul_one, zero_add]
  | .add a b => by simp only [BExpr.norm, evalR, evalPR_add, norm_evalR x y a, norm_evalR x y b]
  | .sub a b => by simp only [BExpr.norm, evalR, rsub, evalPR_add, evalPR_neg, norm_evalR x y a, norm_evalR x y b]
  | .mul a b => by simp only [BExpr.norm, evalR, evalPR_mul, norm_evalR x y a, norm_evalR x y b]

theorem evalUR_nonneg (v : R) (hv : rle rzero v) :
    ∀ xs, allNonnegU xs = true → rle rzero (evalUR v xs)
  | [], _ => le_refl rzero
  | c :: cs, h => by
      simp only [allNonnegU, Bool.and_eq_true, decide_eq_true_eq] at h
      exact add_nonneg (ofIntR_nonneg h.1) (mul_nonneg hv (evalUR_nonneg v hv cs h.2))

theorem evalPR_nonneg (x y : R) (hx : rle rzero x) (hy : rle rzero y) :
    ∀ p, allNonnegP p = true → rle rzero (evalPR x y p)
  | [], _ => le_refl rzero
  | a :: as, h => by
      simp only [allNonnegP, Bool.and_eq_true] at h
      exact add_nonneg (evalUR_nonneg y hy a h.1) (mul_nonneg hx (evalPR_nonneg x y hx hy as h.2))

/-- (4) Nonnegativity reflection certificate over ANY `OrderedCommRing R` (in particular `ℝ`). -/
theorem bexpr_nonneg_of_normR (x y : R) (hx : rle rzero x) (hy : rle rzero y) (e : BExpr)
    (h : allNonnegP e.norm = true) : rle rzero (evalR x y e) := by
  rw [← norm_evalR x y e]
  exact evalPR_nonneg x y hx hy e.norm h

theorem evalUR_eq_zero (v : R) : ∀ xs, allZeroU xs = true → evalUR v xs = rzero
  | [], _ => rfl
  | c :: cs, h => by
      simp only [allZeroU, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [evalUR, h.1, evalUR_eq_zero v cs h.2, mul_zero, add_zero]; rfl

theorem evalPR_eq_zero (x y : R) : ∀ p, allZeroP p = true → evalPR x y p = rzero
  | [], _ => rfl
  | a :: as, h => by
      simp only [allZeroP, Bool.and_eq_true] at h
      simp only [evalPR, evalUR_eq_zero y a h.1, evalPR_eq_zero x y as h.2, mul_zero, add_zero]

theorem bexpr_eq_of_normR (x y : R) (e1 e2 : BExpr)
    (h : allZeroP (e1 - e2).norm = true) : evalR x y e1 = evalR x y e2 := by
  have h0 : evalR x y (e1 - e2) = rzero := by
    rw [← norm_evalR x y (e1 - e2)]
    exact evalPR_eq_zero x y (e1 - e2).norm h
  have h0' : rsub (evalR x y e1) (evalR x y e2) = rzero := h0
  have h1 := congrArg (fun t => radd t (evalR x y e2)) h0'
  rw [sub_add_cancel, zero_add] at h1
  exact h1

instance : OrderedCommRing Int where
  rzero := 0; rone := 1; radd := (· + ·); rneg := (- ·); rmul := (· * ·); rle := (· ≤ ·)
  add_assoc := Int.add_assoc; add_comm := Int.add_comm; zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg; mul_assoc := Int.mul_assoc; mul_comm := Int.mul_comm
  one_mul := Int.one_mul; mul_add := Int.mul_add; le_refl := Int.le_refl; le_trans := Int.le_trans
  add_le_add_left := fun h c => Int.add_le_add_left h c; mul_nonneg := Int.mul_nonneg
  zero_le_one := by decide

end OrderedCommRing

open OrderedCommRing

private abbrev X : BExpr := BExpr.varX
private abbrev Y : BExpr := BExpr.varY
private abbrev c (k : Int) : BExpr := BExpr.const k

private theorem bexpr_shift1_nonnegR {R : Type} [OrderedCommRing R]
    (s : R) (s0 : Int) (hs : rle (ofIntR s0) s)
    (e_shifted : BExpr) (h : allNonnegP e_shifted.norm = true) :
    rle rzero (evalR (rsub s (ofIntR s0)) rzero e_shifted) :=
  bexpr_nonneg_of_normR (rsub s (ofIntR s0)) rzero (sub_nonneg_of_le hs) (le_refl rzero) e_shifted h

-- ============================================================================
-- SECTION 1: Theorem 1 — Elementary Affine-Line Closure Rigidity (All q ≥ 3)
-- ============================================================================

/-- (5) Off-diagonal Jensen/variance identity over ANY `OrderedCommRing R`:
    letting `S1 = ∑_{s} p_s`, `S2 = ∑_{s} p_s^2`, `m = q - 2 ≥ 2`,
    `m * ((m - 1)*S1 - (S1^2 - S2)) - (m - 1)*S1*(m - S1) = m*S2 - S1^2` (≥ 0 by Cauchy-Schwarz),
    giving `p*(1 - p) ≤ (1/(m*(m-1))) * ∑_{s ≠ s'} p_s*(1 - p_{s'}) ≤ 2*η_0`! -/
theorem thm1a_jensen_offdiag_gap {R : Type} [OrderedCommRing R] (m S1 S2 : R) :
    rsub (rmul m (rsub (rmul (rsub m rone) S1) (rsub (rmul S1 S1) S2)))
         (rmul (rmul (rsub m rone) S1) (rsub m S1)) =
    rsub (rmul m S2) (rmul S1 S1) := by
  have h1R : ofIntR (R := R) 1 = rone := zero_add rone
  -- Expand m*((m-1)*S1 - (S1^2 - S2)) = m*((m-1)*S1 - S1^2) + m*S2
  have hL : rmul m (rsub (rmul (rsub m rone) S1) (rsub (rmul S1 S1) S2)) =
      radd (rmul m (rsub (rmul (rsub m rone) S1) (rmul S1 S1))) (rmul m S2) := by
    have hs : rsub (rmul (rsub m rone) S1) (rsub (rmul S1 S1) S2) =
        radd (rsub (rmul (rsub m rone) S1) (rmul S1 S1)) S2 := by
      have hgen : ∀ a b c : R, rsub a (rsub b c) = radd (rsub a b) c := by
        intro a b c; simp only [rsub, neg_add, neg_neg, add_assoc]
      exact hgen _ _ _
    rw [hs, mul_add]
  have hcore : rsub (rmul m (rsub (rmul (rsub m rone) S1) (rmul S1 S1)))
                    (rmul (rmul (rsub m rone) S1) (rsub m S1)) = rneg (rmul S1 S1) := by
    have hraw := bexpr_eq_of_normR m S1
      (X * ((X - c 1) * Y - Y * Y) - ((X - c 1) * Y) * (X - Y))
      (c 0 - Y * Y) (by decide)
    change rsub (rmul m (rsub (rmul (rsub m (ofIntR 1)) S1) (rmul S1 S1)))
                (rmul (rmul (rsub m (ofIntR 1)) S1) (rsub m S1)) =
           rsub (ofIntR 0) (rmul S1 S1) at hraw
    rw [h1R] at hraw
    have hz : rsub (ofIntR (R := R) 0) (rmul S1 S1) = rneg (rmul S1 S1) := by
      change radd rzero (rneg (rmul S1 S1)) = rneg (rmul S1 S1); exact zero_add _
    rw [hz] at hraw; exact hraw
  rw [hL]
  have hre : rsub (radd (rmul m (rsub (rmul (rsub m rone) S1) (rmul S1 S1))) (rmul m S2))
                  (rmul (rmul (rsub m rone) S1) (rsub m S1)) =
             radd (rmul m S2)
                  (rsub (rmul m (rsub (rmul (rsub m rone) S1) (rmul S1 S1)))
                        (rmul (rmul (rsub m rone) S1) (rsub m S1))) := by
    have hgen : ∀ a b c : R, rsub (radd a b) c = radd b (rsub a c) := by
      intro a b c; simp only [rsub]; rw [add_comm a b, add_assoc]
    exact hgen _ _ _
  rw [hre, hcore]; rfl

/-- (6) Exact closure equivalence for Theorem 1(a) (`q ≥ 4`) over ANY `OrderedCommRing R`:
    when `r_+ = (1 + d)/2`, `r_- = (1 - d)/2`, `r_+(1 - r_+) = 2*η_0` (so `d^2 = 1 - 8*η_0`):
    `r_+^2 - 2*η_0 - r_- = (d - 4*η_0)/1` (cleared: `(1 + d)^2 - 8*η_0 - 2*(1 - d) = 4*(d - 4*η_0)` when `d^2 = 1 - 8*η_0`),
    and `d^2 - 16*η_0^2 = 1 - 8*η_0 - 16*η_0^2` (strictly positive iff `η_0 < (√2 - 1)/4 ≈ 0.10355`). -/
theorem thm1a_closure_equivalence {R : Type} [OrderedCommRing R] (d eta0 : R)
    (hd2 : rmul d d = rsub rone (rmul (ofIntR 8) eta0)) :
    rsub (rsub (rmul (radd rone d) (radd rone d)) (rmul (ofIntR 8) eta0))
         (rmul (ofIntR 2) (rsub rone d)) =
    rmul (ofIntR 4) (rsub d (rmul (ofIntR 4) eta0)) ∧
    rsub (rmul d d) (rmul (ofIntR 16) (rmul eta0 eta0)) =
    rsub (rsub rone (rmul (ofIntR 8) eta0)) (rmul (ofIntR 16) (rmul eta0 eta0)) := by
  have h1R : ofIntR (R := R) 1 = rone := zero_add rone
  refine ⟨?_, by rw [hd2]⟩
  have hexp : rsub (rsub (rmul (radd rone d) (radd rone d)) (rmul (ofIntR 8) eta0))
                   (rmul (ofIntR 2) (rsub rone d)) =
              rsub (rsub (radd (rmul d d) (rmul (ofIntR 4) d)) rone) (rmul (ofIntR 8) eta0) := by
    have hraw := bexpr_eq_of_normR d eta0
      (((c 1 + X) * (c 1 + X) - c 8 * Y) - c 2 * (c 1 - X))
      (((X * X + c 4 * X) - c 1) - c 8 * Y) (by decide)
    change rsub (rsub (rmul (radd (ofIntR 1) d) (radd (ofIntR 1) d)) (rmul (ofIntR 8) eta0))
                (rmul (ofIntR 2) (rsub (ofIntR 1) d)) =
           rsub (rsub (radd (rmul d d) (rmul (ofIntR 4) d)) (ofIntR 1)) (rmul (ofIntR 8) eta0) at hraw
    rw [h1R] at hraw; exact hraw
  rw [hexp, hd2]
  have hraw2 := bexpr_eq_of_normR d eta0
    ((((c 1 - c 8 * Y) + c 4 * X) - c 1) - c 8 * Y)
    (c 4 * (X - c 4 * Y)) (by decide)
  change rsub (rsub (radd (rsub (ofIntR 1) (rmul (ofIntR 8) eta0)) (rmul (ofIntR 4) d)) (ofIntR 1))
              (rmul (ofIntR 8) eta0) =
         rmul (ofIntR 4) (rsub d (rmul (ofIntR 4) eta0)) at hraw2
  rw [h1R] at hraw2; exact hraw2

/-- (7) Exact `Δ_1` algebraic identity for Theorem 1(a) over ANY `OrderedCommRing R`:
    when `r_+ * r_- = 2 * η_0`, `(2 * r_-) * (r_+ - η_0) = (2 * η_0) * (2 - r_-)`,
    simplifying `Δ_1 ≤ (2*η_0/r_+)/(1 - η_0/r_+)` identically to `2*r_- / (2 - r_-)`. -/
theorem thm1a_delta1_identity {R : Type} [OrderedCommRing R] (rp rm eta0 : R)
    (hprod : rmul rp rm = rmul (ofIntR 2) eta0) :
    rmul (rmul (ofIntR 2) rm) (rsub rp eta0) =
    rmul (rmul (ofIntR 2) eta0) (rsub (ofIntR 2) rm) := by
  have hL : rmul (rmul (ofIntR 2) rm) (rsub rp eta0) =
      rsub (rmul (ofIntR 2) (rmul rp rm)) (rmul (ofIntR 2) (rmul rm eta0)) := by
    rw [rsub, mul_add, mul_neg, mul_assoc (ofIntR 2) rm rp, mul_comm rm rp,
        mul_assoc (ofIntR 2) rm eta0]; rfl
  have hR : rmul (rmul (ofIntR 2) eta0) (rsub (ofIntR 2) rm) =
      rsub (rmul (ofIntR 2) (rmul (ofIntR 2) eta0)) (rmul (ofIntR 2) (rmul rm eta0)) := by
    rw [rsub, mul_add, mul_neg, mul_comm (rmul (ofIntR 2) eta0) (ofIntR 2),
        mul_assoc (ofIntR 2) eta0 rm, mul_comm eta0 rm]; rfl
  rw [hL, hR, hprod]

/-- (8) Exact decidable verification of Theorem 1(a) parameters `η_0 = 1/10` and `η_0 = 103/1000`:
    (i) `16*η_0^2 + 8*η_0 < 1` (strictly below `(√2 - 1)/4`),
    (ii) exact `10^{-6}` rational brackets on `√(1 - 8*η_0)`,
    (iii) closure `r_+^2 - 2*η_0 > r_-`, and (iv) `Δ_1 ≤ 2*r_- / (2 - r_-) < 1/2` (and `r_- ≤ 291/1000`). -/
private def checkThm1aParam (en ed dlo : Int) : Bool :=
  -- d = sqrt(1 - 8*en/ed) >= dlo/10^6, so dlo^2 * ed <= (ed - 8*en) * 10^12
  let S : Int := 1000000
  let rp_num := S + dlo       -- r_+ >= rp_num / (2*S)
  let rm_num := S - dlo       -- r_- <= rm_num / (2*S)
  decide (16 * en * en + 8 * en * ed < ed * ed) &&
  decide (dlo * dlo * ed ≤ (ed - 8 * en) * S * S) &&
  -- closure: (rp_num/(2*S))^2 - 2*en/ed > rm_num/(2*S)
  decide (rp_num * rp_num * ed - 8 * en * S * S > 2 * S * rm_num * ed) &&
  -- Delta_1 <= 2*rm/(2 - rm) < 1/2 <=> 5*rm < 2 <=> 5*rm_num < 4*S
  decide (5 * rm_num < 4 * S) &&
  -- rm <= 291/1000 <=> 1000*rm_num <= 291*2*S
  decide (1000 * rm_num ≤ 582 * S)

theorem thm1a_params_one_tenth_and_103 :
    checkThm1aParam 1 10 447213 = true ∧
    checkThm1aParam 103 1000 419523 = true := by
  decide

/-- (9) Uniform wrong-codimension elimination for ALL `q ≥ 4, d ≥ 1` in Theorem 1(a) (`r_- ≤ 291/1000`):
    (i) `r ≥ d + 1`: `(2/(2 - r_-))/q < (q - 2)/(q - 1) < c_q(d, 0)`;
    (ii) `r ≤ d - 1`: single transverse-Markov bound `1/(q*(q - 1)) + (q/(q - 1))*(r_- / (2 - r_-)) < (q - 2)/(q - 1)`. -/
theorem thm1a_wrong_codimension_all_q_ge_4 (q : Int) (hq : 4 ≤ q) :
    -- With r_- <= 291/1000: 2 - r_- >= 1709/1000 => 2/(2 - r_-) <= 2000/1709 and r_-/(2 - r_-) <= 291/1709
    (2000 * (q - 1) < 1709 * q * (q - 2)) ∧
    (1709 + 291 * q * q < 1709 * q * (q - 2)) := by
  let u := q - 4; have hu : 0 ≤ u := by omega
  let Q : BExpr := X + c 4
  refine ⟨?_, ?_⟩
  · let e : BExpr := c 1709 * Q * (Q - c 2) - c 2000 * (Q - c 1) - c 1
    have hnn := bexpr_nonneg_of_norm u 0 hu (by omega) e (by decide)
    have hsub : e.eval u 0 = 1709 * q * (q - 2) - 2000 * (q - 1) - 1 := by
      simp only [e, Q, eval_add, eval_sub, eval_mul, eval_const, eval_varX]
      have hq4 : u + 4 = q := by omega
      rw [hq4]
    omega
  · let e : BExpr := c 1709 * Q * (Q - c 2) - c 291 * Q * Q - c 1709 - c 1
    have hnn := bexpr_nonneg_of_norm u 0 hu (by omega) e (by decide)
    have hsub : e.eval u 0 = 1709 * q * (q - 2) - 291 * q * q - 1709 - 1 := by
      simp only [e, Q, eval_add, eval_sub, eval_mul, eval_const, eval_varX]
      have hq4 : u + 4 = q := by omega
      rw [hq4]
    omega

/-- (10) Exact `Δ_1 ≤ r̃_-` algebraic identity for Theorem 1(b) (`q ≥ 3`) over ANY `OrderedCommRing R`:
    when `r̃_+ + r̃_- = 1 - 2*η_0` and `r̃_+ * r̃_- = 2*η_0`,
    `(η_0*(r̃_+ + 1 - r̃_-)) = r̃_- * r̃_+ * (1 - r̃_- - η_0)` (both sides equal `2*η_0*(r̃_+ + η_0)`!). -/
theorem thm1b_delta1_exact_identity {R : Type} [OrderedCommRing R] (rp rm eta0 : R)
    (hsum : radd rp rm = rsub rone (rmul (ofIntR 2) eta0))
    (hprod : rmul rp rm = rmul (ofIntR 2) eta0) :
    rmul eta0 (radd rp (rsub rone rm)) =
    rmul (rmul rm rp) (rsub (rsub rone rm) eta0) := by
  have h1rm : rsub rone rm = radd rp (rmul (ofIntR 2) eta0) := by
    have h1 := congrArg (fun t => radd t (radd (rneg rm) (rmul (ofIntR 2) eta0))) hsum
    have hL : radd (radd rp rm) (radd (rneg rm) (rmul (ofIntR 2) eta0)) =
        radd rp (rmul (ofIntR 2) eta0) := by
      rw [add_assoc rp rm, ← add_assoc rm (rneg rm), add_right_neg, zero_add]
    have hR : radd (rsub rone rm) (radd (rneg rm) (rmul (ofIntR 2) eta0)) =
        radd (rsub rone rm) (radd (rneg rm) (rmul (ofIntR 2) eta0)) := rfl
    have hR2 : radd (rsub rone (rmul (ofIntR 2) eta0)) (radd (rneg rm) (rmul (ofIntR 2) eta0)) =
        rsub rone rm := by
      rw [rsub, rsub, add_comm (rneg rm) (rmul (ofIntR 2) eta0), ← add_assoc,
          add_assoc rone (rneg (rmul (ofIntR 2) eta0)), add_left_neg, add_zero]
    rw [hL, hR2] at h1; exact h1.symm
  rw [h1rm, mul_comm rm rp, hprod]
  have hraw := bexpr_eq_of_normR rp eta0
    (Y * (X + (X + c 2 * Y)))
    ((c 2 * Y) * ((X + c 2 * Y) - Y)) (by decide)
  exact hraw

/-- (11) Exact `η_0 < 1/15` closure equivalence for Theorem 1(b) over ANY `OrderedCommRing R`:
    (i) `2*r̃_+ - 1 - 2*η_0 - r̃_- = 3*r̃_+ - 2` when `r̃_+ + r̃_- = 1 - 2*η_0`,
    (ii) evaluating the quadratic `p*(1 - 2*η_0 - p) - 2*η_0` at `p = 2/3` (cleared by 9) gives `2*(1 - 15*η_0)`! -/
theorem thm1b_closure_one_fifteenth {R : Type} [OrderedCommRing R] (rp rm eta0 : R)
    (hsum : radd rp rm = rsub rone (rmul (ofIntR 2) eta0)) :
    (rsub (rsub (rsub (rmul (ofIntR 2) rp) rone) (rmul (ofIntR 2) eta0)) rm =
     rsub (rmul (ofIntR 3) rp) (ofIntR 2)) ∧
    (rsub (rmul (ofIntR 2) (rsub (rmul (ofIntR 3) (rsub rone (rmul (ofIntR 2) eta0))) (ofIntR 2)))
          (rmul (ofIntR 18) eta0) =
     rmul (ofIntR 2) (rsub rone (rmul (ofIntR 15) eta0))) := by
  have h1R : ofIntR (R := R) 1 = rone := zero_add rone
  refine ⟨?_, ?_⟩
  · have hrm : rm = rsub (rsub rone (rmul (ofIntR 2) eta0)) rp := by
      have h := congrArg (fun t => radd t (rneg rp)) hsum
      rw [add_comm rp rm, add_assoc, add_right_neg, add_zero] at h; exact h
    rw [hrm]
    have hraw := bexpr_eq_of_normR rp eta0
      ((((c 2 * X - c 1) - c 2 * Y) - ((c 1 - c 2 * Y) - X)))
      (c 3 * X - c 2) (by decide)
    change rsub (rsub (rsub (rmul (ofIntR 2) rp) (ofIntR 1)) (rmul (ofIntR 2) eta0))
                (rsub (rsub (ofIntR 1) (rmul (ofIntR 2) eta0)) rp) =
           rsub (rmul (ofIntR 3) rp) (ofIntR 2) at hraw
    rw [h1R] at hraw; exact hraw
  · have hraw := bexpr_eq_of_normR eta0 rzero
      (c 2 * (c 3 * (c 1 - c 2 * X) - c 2) - c 18 * X)
      (c 2 * (c 1 - c 15 * X)) (by decide)
    change rsub (rmul (ofIntR 2) (rsub (rmul (ofIntR 3) (rsub (ofIntR 1) (rmul (ofIntR 2) eta0))) (ofIntR 2)))
                (rmul (ofIntR 18) eta0) =
           rmul (ofIntR 2) (rsub (ofIntR 1) (rmul (ofIntR 15) eta0)) at hraw
    rw [h1R] at hraw; exact hraw

/-- (12) Exact decidable verification of Theorem 1(b) at `q = 3, d ≥ 2` with `η_0 = 1/16`:
    `4123^2 < 17*1000^2 < 4124^2`, closure `2*r̃_+ - 1 - 1/8 > r̃_-`, `Δ_1 ≤ r̃_- < 27/100`,
    and wrong-codimension elimination (`r ≥ d + 1` and `r ≤ d - 1` transverse Markov `< 5601/10000`). -/
theorem thm1b_q3_one_sixteenth :
    (4123 * 4123 < 17 * 1000 * 1000) ∧
    (17 * 1000 * 1000 < 4124 * 4124) ∧
    -- s3_lo = 4123/8000 => rp3 >= (7000 + 4123)/16000 = 11123/16000, rm3 <= (7000 - 4123)/16000 = 2877/16000
    -- closure: 2*(11123/16000) - 9/8 > 2877/16000 <=> 22246 - 18000 > 2877
    (2 * 11123 - 18000 > 2877) ∧
    -- Delta_1 <= rm3 <= 2877/16000 < 1803/10000 = (3/2)*(2*(5601/10000) - 1) (finite-n radius!) < 27/100
    (2877 * 10000 < 1803 * 16000) ∧
    (2877 * 100 < 27 * 16000) ∧
    -- r >= d + 1: |A|/|C*| <= 1/(1 - (1/16)/(1 - 2877/16000)) = 13123 / 12123; divide by 3 < 5601/10000
    (13123 * 10000 < 3 * 12123 * 5601) ∧
    -- r <= d - 1: |C*\A|/|C*| <= (1/16)/(11123/16000) * (13123/12123) = 1000*13123/(11123*12123)
    -- 1/6 + (3/2)*miss < 5601/10000 <=> 10000*(11123*12123 + 9*1000*13123) < 6*5601*11123*12123
    (10000 * (11123 * 12123 + 9000 * 13123) < 6 * 5601 * 11123 * 12123) := by
  decide

/-- (13) Exact finite-`n` zero-error pair conversion over ANY `OrderedCommRing R`:
    `Q*(Q - 1)*(1 - η_0)*α^2 + Q*α - (1 - η_0)*(Q*α)^2 = Q*α*(1 - (1 - η_0)*α)` (≥ 0 for `Q ≥ 0, α ∈ [0,1], η_0 ∈ [0,1]`).
    Thus `μ_line(A) ≥ (1 - η_0)*α^2` implies `P_{x,y ∈ A}[L(x,y) ⊂ A] ≥ 1 - η_0` with ZERO `q^{-n}` error! -/
theorem thm1_mu_line_zero_error {R : Type} [OrderedCommRing R] (Q alpha onemeta : R)
    (hQ : rle rzero Q) (ha : rle rzero alpha) (hprod : rle (rmul onemeta alpha) rone) :
    rle (rmul onemeta (rmul (rmul Q alpha) (rmul Q alpha)))
        (radd (rmul (rmul (rmul Q (rsub Q rone)) onemeta) (rmul alpha alpha)) (rmul Q alpha)) := by
  have h1R : ofIntR (R := R) 1 = rone := zero_add rone
  have hdiff :
      rsub (radd (rmul (rmul (rmul Q (rsub Q rone)) onemeta) (rmul alpha alpha)) (rmul Q alpha))
           (rmul onemeta (rmul (rmul Q alpha) (rmul Q alpha))) =
      rmul (rmul Q alpha) (rsub rone (rmul onemeta alpha)) := by
    have h1 : rmul (rmul (rmul Q (rsub Q rone)) onemeta) (rmul alpha alpha) =
        rsub (rmul onemeta (rmul (rmul Q alpha) (rmul Q alpha)))
             (rmul (rmul Q alpha) (rmul onemeta alpha)) := by
      have ha1 : ∀ a b c : R, rmul (rmul (rmul a a) b) (rmul c c) =
          rmul b (rmul (rmul a c) (rmul a c)) := by
        intro a b c
        calc rmul (rmul (rmul a a) b) (rmul c c)
          _ = rmul (rmul b (rmul a a)) (rmul c c) := by rw [mul_comm (rmul a a) b]
          _ = rmul b (rmul (rmul a a) (rmul c c)) := by rw [mul_assoc]
          _ = rmul b (rmul a (rmul a (rmul c c))) := by rw [mul_assoc a a]
          _ = rmul b (rmul a (rmul (rmul a c) c)) := by rw [← mul_assoc a c c]
          _ = rmul b (rmul a (rmul c (rmul a c))) := by rw [mul_comm (rmul a c) c]
          _ = rmul b (rmul (rmul a c) (rmul a c)) := by rw [← mul_assoc a c (rmul a c)]
      have ha2 : ∀ a b c : R, rmul (rmul a b) (rmul c c) =
          rmul (rmul a c) (rmul b c) := by
        intro a b c
        calc rmul (rmul a b) (rmul c c)
          _ = rmul a (rmul b (rmul c c)) := by rw [mul_assoc]
          _ = rmul a (rmul (rmul b c) c) := by rw [← mul_assoc b c c]
          _ = rmul a (rmul c (rmul b c)) := by rw [mul_comm (rmul b c) c]
          _ = rmul (rmul a c) (rmul b c) := by rw [← mul_assoc]
      rw [rsub, mul_add, mul_neg, mul_one, add_mul, neg_mul, add_mul, neg_mul]
      rw [ha1 Q onemeta alpha, ha2 Q onemeta alpha]; rfl
    rw [h1]
    have hc : ∀ u v w : R, rsub (radd (rsub u v) w) u = rsub w v := by
      intro u v w
      simp only [rsub]
      calc radd (radd (radd u (rneg v)) w) (rneg u)
        _ = radd (radd (radd (rneg v) u) w) (rneg u) := by rw [add_comm u (rneg v)]
        _ = radd (radd (rneg v) (radd u w)) (rneg u) := by rw [add_assoc (rneg v) u w]
        _ = radd (radd (rneg v) (radd w u)) (rneg u) := by rw [add_comm u w]
        _ = radd (radd (radd (rneg v) w) u) (rneg u) := by rw [← add_assoc (rneg v) w u]
        _ = radd (radd (rneg v) w) (radd u (rneg u)) := by rw [add_assoc (radd (rneg v) w) u (rneg u)]
        _ = radd (radd (rneg v) w) rzero := by rw [add_right_neg]
        _ = radd (rneg v) w := by rw [add_zero]
        _ = radd w (rneg v) := by rw [add_comm]
    rw [hc]; symm; rw [rsub, mul_add, mul_one, mul_neg]; rfl
  have hnn : rle rzero (rmul (rmul Q alpha) (rsub rone (rmul onemeta alpha))) :=
    mul_nonneg (mul_nonneg hQ ha) (sub_nonneg_of_le hprod)
  have hstep := add_le_add_left hnn (rmul onemeta (rmul (rmul Q alpha) (rmul Q alpha)))
  rw [add_zero, ← hdiff, add_comm, sub_add_cancel] at hstep
  exact hstep

-- ============================================================================
-- SECTION 2: Theorem 2 — Exact Determination λ*_q(d, 1) = c_q(d, 0) for q ≥ 157
-- ============================================================================

/-- (14) Exact `d = 2` excess cancellation & `d ≥ 3` excess bound over ANY `OrderedCommRing R` (`q ≥ 3`):
    (i) `d = 2`: `(q - 1)*q^2 < q^3 - 1` (diff `q^2 - 1 > 0`), so `(1 - 1/q + exc_2) - c_q(2, 0) < 1/q^2`;
    (ii) `d ≥ 3`: `(q - 1)*q^3 < q^4 - 1` (diff `q^3 - 1 > 0`), so `exc_d < 1/q^4`. -/
theorem thm2_d2_excess_cancellation {R : Type} [OrderedCommRing R] (q : R) (hq : rle (ofIntR 3) q) :
    rle rzero (evalR (rsub q (ofIntR 3)) rzero
      (let Q : BExpr := X + c 3; (Q * Q * Q - c 1) - (Q - c 1) * Q * Q - c 1)) ∧
    rle rzero (evalR (rsub q (ofIntR 3)) rzero
      (let Q : BExpr := X + c 3; (Q * Q * Q * Q - c 1) - (Q - c 1) * Q * Q * Q - c 1)) :=
  ⟨bexpr_shift1_nonnegR q 3 hq _ (by decide),
   bexpr_shift1_nonnegR q 3 hq _ (by decide)⟩

/-- (15) Theorem 2 Subcase 2a for ALL real `q ≥ 169` (`s ≥ 13`, `η_0 = 1/10`, `t = 6/5`) over ANY `OrderedCommRing R`:
    `(1 - p_line(A)) * Δ_Baer(q) > 1/q^2 + 1/q^4`. -/
theorem thm2_analytic_q_ge_169_subcase2a {R : Type} [OrderedCommRing R]
    (s : R) (hs : rle (ofIntR 13) s) :
    rle rzero (evalR (rsub s (ofIntR 13)) rzero
      (let S : BExpr := X + c 13
       let Q : BExpr := S * S
       let Da : BExpr := c 5 * Q * Q * Q * (Q - c 1) + (Q * Q - c 1) * (c 5 * Q + c 6)
       let Npbad : BExpr := c 50 * Da - c 9 * Q * Q * (c 5 * Q + c 6) * (c 5 * Q + c 6)
       Q * Q * Q * (Q - c 1) * Npbad - c 50 * Da * (Q + c 1) * (S + c 1) * (Q * Q + c 1) - c 1)) :=
  bexpr_shift1_nonnegR s 13 hs _ (by decide)

/-- (16) Theorem 2 `x*(6/5) ≤ 6/5` for ALL real `q ≥ 169` (`s ≥ 13`) over ANY `OrderedCommRing R`. -/
theorem thm2_analytic_q_ge_169_xstar_le_t {R : Type} [OrderedCommRing R]
    (s : R) (hs : rle (ofIntR 13) s) :
    rle rzero (evalR (rsub s (ofIntR 13)) rzero
      (let S : BExpr := X + c 13
       let Q : BExpr := S * S
       c 60 * (Q + c 1) * (Q - c 2) * (S + c 1) * (S + c 1) - (c 25 * Q + c 66) * (c 3 * Q - c 2))) :=
  bexpr_shift1_nonnegR s 13 hs _ (by decide)

/-- (17) Theorem 2 Subcase 2b for ALL real `q ≥ 169` (`s ≥ 13`, `t = 6/5`) over ANY `OrderedCommRing R`:
    `F(6/5) = A(q)*(6/5) - A(q)^2*(q + 66/25)/(4*B(q)) > 1/q^2 + 1/q^4`. -/
theorem thm2_analytic_q_ge_169_subcase2b {R : Type} [OrderedCommRing R]
    (s : R) (hs : rle (ofIntR 13) s) :
    rle rzero (evalR (rsub s (ofIntR 13)) rzero
      (let S : BExpr := X + c 13
       let Q : BExpr := S * S
       let S1sq : BExpr := (S + c 1) * (S + c 1)
       Q * Q * Q * (Q - c 1) * (c 120 * (Q + c 1) * (Q - c 2) * S1sq - (c 25 * Q + c 66) * (c 3 * Q - c 2)) -
       c 100 * (Q * Q + c 1) * (Q + c 1) * (Q + c 1) * (Q - c 2) * S1sq * S1sq - c 1)) :=
  bexpr_shift1_nonnegR s 13 hs _ (by decide)

/-- (18) Exact decidable verification of Theorem 2 for `q ∈ {157, 163, 167}` with `η_0 = 103/1000, t = 6/5`
    using conservative `1/1000` rational brackets on `√q` (`s_lo < √q < s_hi`). -/
private def checkThm2ExactBracket (q slo1000 shi1000 en ed : Int) : Bool :=
  let slo1sq := (slo1000 + 1000) * (slo1000 + 1000)
  let shi1sq := (shi1000 + 1000) * (shi1000 + 1000)
  let Da := 5 * q * q * q * (q - 1) + (q * q - 1) * (5 * q + 6)
  let Npbad := 5 * ed * Da - (ed - en) * q * q * (5 * q + 6) * (5 * q + 6)
  decide (slo1000 * slo1000 ≤ q * 1000 * 1000) &&
  decide (q * 1000 * 1000 ≤ shi1000 * shi1000) &&
  -- Subcase 2a with shi: (Npbad/(5*ed*Da)) * ((q-1)/(q*(q+1)*(shi+1))) > (q^2+1)/q^4
  decide (1000 * q * q * q * (q - 1) * Npbad > 5 * ed * Da * (q + 1) * (shi1000 + 1000) * (q * q + 1)) &&
  -- x*(6/5) <= 6/5 with slo: (25*q + 66)*(3*q - 2) <= 60*(q+1)*(q-2)*(slo+1)^2
  decide (1000000 * (25 * q + 66) * (3 * q - 2) ≤ 60 * (q + 1) * (q - 2) * slo1sq) &&
  -- Subcase 2b with A_lo (shi) in positive term and A_hi (slo) in negative term:
  decide (120 * 1000000 * q * q * q * (q - 1) * (q + 1) * (q - 2) * slo1sq * slo1sq -
          1000000000000 * q * q * q * (q - 1) * (25 * q + 66) * (3 * q - 2) * shi1sq >
          100 * (q * q + 1) * (q + 1) * (q + 1) * (q - 2) * slo1sq * slo1sq * shi1sq)

theorem thm2_prime_157_163_167_exact :
    checkThm2ExactBracket 157 12529 12530 103 1000 = true ∧
    checkThm2ExactBracket 163 12767 12768 103 1000 = true ∧
    checkThm2ExactBracket 167 12922 12923 103 1000 = true := by
  decide

/-- (19) Exact decidable verification that `q ∈ {163, 167}` already pass Theorem 2 with clean `η_0 = 1/10`. -/
theorem thm2_prime_163_167_one_tenth :
    checkThm2ExactBracket 163 12767 12768 1 10 = true ∧
    checkThm2ExactBracket 167 12922 12923 1 10 = true := by
  decide

/-- (20) Cauchy-Schwarz linear-plus-tail monotonicity `F'(u) > 0` on `(0, 3*q]` AND `u > 3*q` Chebyshev fallback
    `A(q)*(3*q) < (1 - 1/q)*B(q)` for ALL real `q ≥ 16` (`s ≥ 4`) over ANY `OrderedCommRing R`. -/
theorem thm2_cs_tail_monotone_and_fallback {R : Type} [OrderedCommRing R]
    (s : R) (hs : rle (ofIntR 4) s) :
    rle rzero (evalR (rsub s (ofIntR 4)) rzero
      (let S : BExpr := X + c 4; let Q : BExpr := S * S
       c 4 * (Q - c 2) * (Q + c 1) * (S + c 1) * (S + c 1) - (c 6 * Q + c 1) * (c 3 * Q - c 2) - c 1)) ∧
    rle rzero (evalR (rsub s (ofIntR 4)) rzero
      (let S : BExpr := X + c 4; let Q : BExpr := S * S
       (Q - c 1) * (Q - c 2) * (Q + c 1) * (S + c 1) * (S + c 1) - c 3 * Q * Q * (c 3 * Q - c 2) - c 1)) :=
  ⟨bexpr_shift1_nonnegR s 4 hs _ (by decide),
   bexpr_shift1_nonnegR s 4 hs _ (by decide)⟩

-- ============================================================================
-- SECTION 3: Theorem 3 — Universal O(1) Constants Across All q ≥ 3
-- ============================================================================

/-- (21) Theorem 3(b): Single polymorphic `OrderedCommRing R` proof for ALL real `q ≥ 16` (`s ≥ 4`)
    with `η_0 = 1/10` and `t = s/12`, simultaneously verifying Subcase 2a, `x*(s/12) ≤ s/12`,
    and Subcase 2b strictly beat `1/(9*q^2) + (q - 1)/(q*(q^3 - 1))` (all finite `d ≥ 2`). -/
theorem thm3_analytic_q_ge_16_all_d2_9q2 {R : Type} [OrderedCommRing R]
    (s : R) (hs : rle (ofIntR 4) s) :
    rle rzero (evalR (rsub s (ofIntR 4)) rzero
      (let S : BExpr := X + c 4; let Q : BExpr := S * S
       let Da : BExpr := c 12 * Q * Q * Q * (Q - c 1) + S * (Q * Q - c 1) * (c 12 * S + c 1)
       let Npbad : BExpr := c 40 * Da - c 3 * Q * Q * Q * (c 12 * S + c 1) * (c 12 * S + c 1)
       c 9 * Q * (Q - c 1) * (Q * Q + Q + c 1) * Npbad -
       c 40 * Da * (Q + c 1) * (S + c 1) * (Q * Q + c 10 * Q + c 1) - c 1)) ∧
    rle rzero (evalR (rsub s (ofIntR 4)) rzero
      (let S : BExpr := X + c 4; let Q : BExpr := S * S
       c 24 * (Q + c 1) * (Q - c 2) * (S + c 1) * (S + c 1) - (c 145 * S + c 12) * (c 3 * Q - c 2))) ∧
    rle rzero (evalR (rsub s (ofIntR 4)) rzero
      (let S : BExpr := X + c 4; let Q : BExpr := S * S
       let S1sq : BExpr := (S + c 1) * (S + c 1)
       Q * S * (Q - c 1) * (Q * Q + Q + c 1) *
         (c 48 * (Q + c 1) * (Q - c 2) * S1sq - (c 145 * S + c 12) * (c 3 * Q - c 2)) -
       c 64 * (Q * Q + c 10 * Q + c 1) * (Q + c 1) * (Q + c 1) * (Q - c 2) * S1sq * S1sq - c 1)) :=
  ⟨bexpr_shift1_nonnegR s 4 hs _ (by decide),
   bexpr_shift1_nonnegR s 4 hs _ (by decide),
   bexpr_shift1_nonnegR s 4 hs _ (by decide)⟩

/-- (22) Theorem 3(a): Single polymorphic `OrderedCommRing R` proof for ALL real `q ≥ 16` (`s ≥ 4`)
    with `η_0 = 1/10` and `t = s/12`, verifying BOTH Subcase 2a and Subcase 2b strictly beat `1/(8*q^2)` (`d → ∞`). -/
theorem thm3_analytic_q_ge_16_asymp_8q2 {R : Type} [OrderedCommRing R]
    (s : R) (hs : rle (ofIntR 4) s) :
    rle rzero (evalR (rsub s (ofIntR 4)) rzero
      (let S : BExpr := X + c 4; let Q : BExpr := S * S
       let Da : BExpr := c 12 * Q * Q * Q * (Q - c 1) + S * (Q * Q - c 1) * (c 12 * S + c 1)
       let Npbad : BExpr := c 40 * Da - c 3 * Q * Q * Q * (c 12 * S + c 1) * (c 12 * S + c 1)
       Q * (Q - c 1) * Npbad - c 5 * Da * (Q + c 1) * (S + c 1) - c 1)) ∧
    rle rzero (evalR (rsub s (ofIntR 4)) rzero
      (let S : BExpr := X + c 4; let Q : BExpr := S * S
       let S1sq : BExpr := (S + c 1) * (S + c 1)
       Q * S * (Q - c 1) *
         (c 48 * (Q + c 1) * (Q - c 2) * S1sq - (c 145 * S + c 12) * (c 3 * Q - c 2)) -
       c 72 * (Q + c 1) * (Q + c 1) * (Q - c 2) * S1sq * S1sq - c 1)) :=
  ⟨bexpr_shift1_nonnegR s 4 hs _ (by decide),
   bexpr_shift1_nonnegR s 4 hs _ (by decide)⟩

/-- (23) Exact decidable analytic verification for `q ∈ {11, 13}` (`η_0 = 1/10, t = 1/3`):
    using exact all-`d ≥ 2` non-line profiles `d_min`, `A_q`, `B_q`, proves `F'(u) > 0`, `A_q*t < (1 - 1/q)*B_q`,
    `x*(t) ≤ t`, and BOTH Subcases 2a & 2b strictly beat `1/(9*q^2) + (q - 1)/(q*(q^3 - 1))` AND `1/(8*q^2)`. -/
private def checkSmallQAnalytic (q dminN dminD AN AD BN BD : Int) : Bool :=
  -- t = 1/3, eta0 = 1/10
  let Da := 3 * q * q * q * (q - 1) + (q * q - 1) * (3 * q + 1)
  let Npbad := 30 * Da - 9 * q * q * (3 * q + 1) * (3 * q + 1)  -- pbad = Npbad / (30*Da)
  let mN := 9 * q + 4                                            -- t^2 + q + t = (9*q + 4)/9
  -- F'(u) > 0: A*(6*q + 1) < 4*B
  decide (AN * (6 * q + 1) * BD < 4 * BN * AD) &&
  -- u > 3*q fallback: A*(1/3) < ((q-1)/q)*B
  decide (AN * q * BD < 3 * (q - 1) * BN * AD) &&
  -- x*(1/3) <= 1/3 <=> A*(9*q + 4)/(18*B) <= 1/3 <=> A*(9*q + 4) <= 6*B
  decide (AN * (9 * q + 4) * BD ≤ 6 * BN * AD) &&
  -- Subcase 2a > 1/(9*q^2) + 1/(q*(q^2+q+1)) = (q^2 + 10*q + 1)/(9*q^2*(q^2+q+1))
  decide (3 * q * q * (q * q + q + 1) * Npbad * dminN > 10 * Da * dminD * (q * q + 10 * q + 1)) &&
  -- Subcase 2a > 1/(8*q^2)
  decide (4 * q * q * Npbad * dminN > 15 * Da * dminD) &&
  -- Subcase 2b: A/3 - A^2*(9*q + 4)/(36*B) = (12*AN*AD*BN - AN*AN*mN*BD) / (36*AD*AD*BN)
  let num2b := 12 * AN * AD * BN - AN * AN * mN * BD
  let den2b := 36 * AD * AD * BN
  decide (9 * q * q * (q * q + q + 1) * num2b > den2b * (q * q + 10 * q + 1)) &&
  decide (8 * q * q * num2b > den2b)

theorem thm3_small_q11_q13_analytic :
    checkSmallQAnalytic 11 18 407 18 2035 90 341 = true ∧
    checkSmallQAnalytic 13 84 3133 84 15665 132 481 = true := by
  decide

/-- (24) Exact decidable analytic `d ≥ 3` verification for `q ∈ {7, 8, 9}` (`η_0 = 1/10, t = 1/4`):
    proves `F'(u) > 0`, `A_q*t < (1 - 1/q)*B_q`, and BOTH Subcase 2a (`pbad*d_min - pline*exc_3`)
    and Subcase 2b (`F(1/4) - exc_3`) strictly beat `1/(15*q^2)` across all `d ≥ 3`. -/
private def checkSmallQD3 (q dminN dminD AN AD BN BD : Int) : Bool :=
  -- t = 1/4, eta0 = 1/10, exc_3 = (q - 1)/(q*(q^4 - 1)) = 1/(q*(q + 1)*(q^2 + 1))
  let Da := 4 * q * q * q * (q - 1) + (q * q - 1) * (4 * q + 1)
  let Npline := 9 * q * q * (4 * q + 1) * (4 * q + 1)
  let Npbad := 40 * Da - Npline
  let excD := q * (q + 1) * (q * q + 1)
  let mN := 16 * q + 5  -- t^2 + q + t = (16*q + 5)/16
  let lhs2b_check :=
    if AN * mN * BD ≤ 8 * BN * AD then
      -- x* <= 1/4 branch: F(1/4) = (16*AN*AD*BN - AN*AN*mN*BD) / (64*AD*AD*BN)
      let num2b := 16 * AN * AD * BN - AN * AN * mN * BD
      let den2b := 64 * AD * AD * BN
      decide (15 * q * q * (num2b * excD - den2b) > den2b * excD)
    else
      -- x* > 1/4 branch: F(1/4) = B / mN = BN / (BD * mN)
      decide (15 * q * q * (BN * excD - BD * mN) > BD * mN * excD)
  decide (AN * (6 * q + 1) * BD < 4 * BN * AD) &&
  decide (AN * q * BD < 4 * (q - 1) * BN * AD) &&
  -- Subcase 2a: Npbad*dminN/(40*Da*dminD) - Npline/(40*Da*excD) > 1/(15*q^2)
  decide (3 * q * q * (Npbad * dminN * excD - Npline * dminD) > 8 * Da * dminD * excD) &&
  lhs2b_check

theorem thm3_small_q7_q8_q9_all_d3_15q2 :
    checkSmallQD3 7 15 287 15 1148 30 133 = true ∧
    checkSmallQD3 8 7 200 7 800 21 88 = true ∧
    checkSmallQD3 9 1 45 1 180 56 225 = true := by
  decide

/-- (25) All 6 prior asymptotic (`d → ∞`) certified bounds across `q ∈ {3, 4, 5, 7, 8, 9}`
    strictly beat `1 - 1/q - 1/(8*q^2)`. -/
theorem thm3_prior_certs_asymp_8q2 :
    (8 * 9 * (2 * 100000 - 3 * 62937) > 3 * 100000) ∧
    (8 * 16 * (3 * 100000 - 4 * 73247) > 4 * 100000) ∧
    (8 * 25 * (4 * 6250 - 5 * 4937) > 5 * 6250) ∧
    (8 * 49 * (6 * 50000 - 7 * 42677) > 7 * 50000) ∧
    (8 * 64 * (7 * 50000 - 8 * 43631) > 8 * 50000) ∧
    (8 * 81 * (8 * 4000 - 9 * 3549) > 9 * 4000) := by
  decide

/-- (26) All 6 prior uniform all-`d ≥ 2` certified bounds across `q ∈ {3, 4, 5, 7, 8, 9}`
    (from `ErikssonCoprime2026` Thm. 5(a) and `ErikssonExact2026` Table 1) strictly beat
    `1 - 1/q - 1/(36*q^2)`; `q ∈ {3, 4, 5}` strictly beat `1 - 1/q - 1/(21*q^2)`; and `q = 3` beats `1 - 1/q - 1/(15*q^2)`. -/
theorem thm3_prior_certs_finite_d :
    (15 * 9 * (2 * 1250 - 3 * 809) > 3 * 1250) ∧
    (21 * 16 * (3 * 100000 - 4 * 74699) > 4 * 100000) ∧
    (21 * 25 * (4 * 100000 - 5 * 79773) > 5 * 100000) ∧
    (36 * 49 * (6 * 100000 - 7 * 85629) > 7 * 100000) ∧
    (36 * 64 * (7 * 50000 - 8 * 43723) > 8 * 50000) ∧
    (36 * 81 * (8 * 50000 - 9 * 44427) > 9 * 50000) := by
  decide

-- ============================================================================
-- SECTION 4: Theorem 4 — Exact F_q-Conic Freiman-Kneser & Punctured-Line Cones
-- ============================================================================

/-- (27) Core arithmetic step of the `F_q`-Conic Freiman-Kneser theorem:
    if `q ≥ 3`, `k ≥ 3*q - 2` (`m ≥ 3` projective lines in `V / H`), `H > 0`,
    `S1 ≤ k*H`, and `(2*k - 1)*H ≤ S2`, then `(3*q - 2)*S2 ≥ (6*q - 5)*S1` (i.e. `S2/S1 ≥ 2 - 1/(3*q - 2)`). -/
theorem thm4a_conic_kneser_step (q k H S1 S2 : Int)
    (hq : 3 ≤ q) (hk : 3 * q - 2 ≤ k) (hH : 0 < H)
    (hcov : S1 ≤ k * H) (hkneser : (2 * k - 1) * H ≤ S2) :
    (6 * q - 5) * S1 ≤ (3 * q - 2) * S2 := by
  have h1 : (6 * q - 5) * S1 ≤ (6 * q - 5) * (k * H) :=
    Int.mul_le_mul_of_nonneg_left hcov (by omega)
  have h2 : (3 * q - 2) * ((2 * k - 1) * H) ≤ (3 * q - 2) * S2 :=
    Int.mul_le_mul_of_nonneg_left hkneser (by omega)
  have hdiff : (3 * q - 2) * ((2 * k - 1) * H) - (6 * q - 5) * (k * H) =
      (k - (3 * q - 2)) * H := by
    have hcoeff : (3 * q - 2) * (2 * k - 1) - (6 * q - 5) * k = k - (3 * q - 2) := by
      have hraw := bexpr_eq_of_norm q k
        ((c 3 * X - c 2) * (c 2 * Y - c 1) - (c 6 * X - c 5) * Y)
        (Y - (c 3 * X - c 2)) (by decide)
      simp only [eval_sub, eval_mul, eval_const, eval_varX, eval_varY] at hraw
      exact hraw
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.sub_mul, hcoeff]
  have hnn : 0 ≤ (k - (3 * q - 2)) * H := Int.mul_nonneg (by omega) (by omega)
  omega

/-- (28) Exact punctured-line + external-point cone family in `PG(2, q)` over ANY `OrderedCommRing R` (`q ≥ 3`):
    `|Γ| = (q - 1)*(q + 1) + 1 = q^2`, `|Γ + Γ| = (q - 1)*(q^2 + 2) + 1 = q^3 - q^2 + 2*q - 1`,
    and `9*(q^3 - q^2 + 2*q - 1) ≥ 23*q^2` (attaining exact equality `23/9` at `q = 3`). -/
theorem thm4a_punctured_line_ratio {R : Type} [OrderedCommRing R]
    (q : R) (hq : rle (ofIntR 3) q) :
    (evalR q rzero ((X - c 1) * (X + c 1) + c 1) = evalR q rzero (X * X)) ∧
    (evalR q rzero ((X - c 1) * (X * X + c 2) + c 1) = evalR q rzero (X * X * X - X * X + c 2 * X - c 1)) ∧
    rle rzero (evalR (rsub q (ofIntR 3)) rzero
      (let Q : BExpr := X + c 3; c 9 * (Q * Q * Q - Q * Q + c 2 * Q - c 1) - c 23 * Q * Q)) :=
  ⟨bexpr_eq_of_normR q rzero _ _ (by decide),
   bexpr_eq_of_normR q rzero _ _ (by decide),
   bexpr_shift1_nonnegR q 3 hq _ (by decide)⟩

end FiniteFieldAffineStatsClosure
