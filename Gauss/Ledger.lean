import Gauss.FortyOne

/-!
Page 155 of the Mathematische Brouillons (SUB Göttingen, Handb. 5).
The table is a proposed reading. A positive first coefficient fixes
the sign of each triple. The signed divisor records that choice.
All arithmetic is checked by reduction in the kernel.
-/

namespace Gauss.Ledger

open Gauss.Descent Gauss.FortyOne

structure Entry where
  t : Triple
  M : ℤ
  g : ℤ
  d : ℤ
  b : ℤ
  a : ℤ

def Entry.v (e : Entry) : Triple := ⟨e.a,e.b,1⟩

def rows : List Entry :=
[
  ⟨⟨3, -1, 0⟩, 14, 1, -14, 3, -19⟩,
  ⟨⟨7, -2, 0⟩, 15, 1, -15, -4, 1⟩,
  ⟨⟨5, 2, -1⟩, 2, 1, 2, -1, -9⟩,
  ⟨⟨39, -32, 6⟩, 49, 1, 49, 13, -27⟩,
  ⟨⟨17, 33, -11⟩, 48, 4, 12, -1, -8⟩,
  ⟨⟨139, -61, 6⟩, 4, 1, -4, 1, -15⟩,
  ⟨⟨1085, -325, 3⟩, 12, 2, -6, -1, -8⟩,
  ⟨⟨3688, -273, -231⟩, 8, 1, -8, 1, -15⟩,
  ⟨⟨9498, 211, -860⟩, 3, 1, -3, -1, -8⟩,
  ⟨⟨10691, 15482, -5389⟩, 16, 1, 16, -7, 17⟩,
  ⟨⟨147697, -2037, -11831⟩, 28, 2, 14, -2, -3⟩,
  ⟨⟨31681, -55311, 13376⟩, 6, 1, -6, -1, -11⟩,
  ⟨⟨527443, -187526, 10024⟩, 29, 1, 29, -12, 28⟩,
  ⟨⟨74070, -385140, 105463⟩, 7, 1, -7, -2, -3⟩,
  ⟨⟨3522988, -761609, -75423⟩, 12, 1, -12, 5, -23⟩,
  ⟨⟨10643034, -2669967, -120806⟩, 61, 1, 61, -12, 22⟩,
  ⟨⟨3018273, -3137848, 656146⟩, 7, 1, -7, -1, -6⟩,
  ⟨⟨24809056, -6101543, -317035⟩, 14, 1, -14, 5, -31⟩,
  ⟨⟨77445441, -21442477, -294959⟩, 20, 2, -10, 1, -14⟩,
  ⟨⟨197547105, -36554680, -6013239⟩, 14, 1, -14, -1, -13⟩,
  ⟨⟨272879389, -2222924, -22305278⟩, 11, 1, -11, 2, -18⟩,
  ⟨⟨621091062, 29885908, -60902595⟩, 5, 1, -5, 1, -14⟩,
  ⟨⟨1993391807, 458863609, -300722660⟩, 28, 1, -28, 13, -55⟩,
  ⟨⟨8968154257, 416179788, -874941608⟩, 17, 1, 17, -3, -8⟩,
  ⟨⟨3113879708, -3888618059, 865832221⟩, 10, 1, -10, 1, -9⟩,
  ⟨⟨15195913673, -7361056330, 856722834⟩, 21, 1, -21, 5, -38⟩,
  ⟨⟨33505707054, -18610730719, 2579277889⟩, 56, 1, -56, -15, 57⟩,
  ⟨⟨7847688556, 26029408274, -8208669777⟩, 49, 1, 49, -11, 23⟩,
  ⟨⟨101016584601, 3587680721, -9536228721⟩, 4, 2, -2, -1, -8⟩,
  ⟨⟨135026194843, 260351703965, -86859366824⟩, 72, 3, 24, 1, -15⟩
  ]

def endpoint := scale (-1) w

/-- Rational enclosure for 10000 times the real multiplier. -/
def mid (e : Entry) : ℤ := 10000 * e.a + 34482 * e.b + 118902
def err (e : Entry) : ℤ := |e.b| + 1

def Entry.check (e : Entry) (y : Triple) : Bool :=
  decide (content e.t = 1 ∧ |norm 41 e.t| = e.M ∧ e.M > 1 ∧
    content (adj 41 e.t) = e.g ∧ |e.d| * e.g = e.M ∧
    mul 41 e.t e.v = scale e.d y ∧ content (mul 41 e.t e.v) = |e.d| ∧
    2*|e.b| ≤ |e.d| ∧ |mid e| + err e < 10000 * |e.d|)

/-- Pair each entry with the next row, supplying the endpoint only
for the last multiplication. The lists have equal length for a nonempty run. -/
def replay (es : List Entry) : Bool :=
  let targets := (es.drop 1).map Entry.t ++ [endpoint]
  (es.zip targets).all fun (e,y) => e.check y

def excess : List ℕ :=
  (rows.zipIdx 1).filterMap fun (e,i) =>
    if 10000 * |e.d| < 2*(|mid e| - err e) then some i else none

def separated (e : Entry) : Bool :=
  decide (2*(|mid e|+err e) < 10000*|e.d| ∨ 10000*|e.d| < 2*(|mid e|-err e))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem entire_run :
    rows.length = 30 ∧ replay rows = true ∧ norm 41 endpoint = -1 ∧
    rows.all separated = true ∧ excess = [4,15,25] := by
  decide +kernel

theorem enclosure {ν : ℝ} (hν : ν^3 = 41) (e : Entry) :
    |10000 * eval ν e.v - mid e| ≤ (err e : ℝ) := by
  have ho : Odd 3 := by decide
  have hlo : 3448217/1000000 < ν := by apply ho.pow_lt_pow.mp; rw [hν]; norm_num
  have hhi : ν < 3448218/1000000 := by apply ho.pow_lt_pow.mp; rw [hν]; norm_num
  have h₁ : |10000*ν - 34482| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h₂ : |10000*ν^2 - 118902| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith)
  simp only [eval, Entry.v, mid, err]
  push_cast
  rw [show 10000*((e.a:ℝ)+e.b*ν+1*ν^2) - (10000*e.a+34482*e.b+118902) =
      e.b*(10000*ν-34482)+(10000*ν^2-118902) by ring]
  refine le_trans (abs_add_le ..) (add_le_add ?_ h₂)
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left h₁ (abs_nonneg (e.b:ℝ))

/-- The restarted calculation at the bottom of the leaf. -/
theorem fork :
    mul 41 ⟨5,2,-1⟩ ⟨-9,-1,1⟩ = scale 2 ⟨39,-32,6⟩ ∧
    mul 41 ⟨39,-32,6⟩ ⟨-27,13,1⟩ = scale 49 ⟨17,33,-11⟩ ∧
    mul 41 ⟨5,2,-1⟩ ⟨-15,1,1⟩ = scale (-2) ⟨17,33,-11⟩ ∧
    mul 41 ⟨-9,-1,1⟩ ⟨-27,13,1⟩ = scale (-49) ⟨-15,1,1⟩ := by decide

end Gauss.Ledger
