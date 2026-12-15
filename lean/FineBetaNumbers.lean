/- Adapted under Apache-2.0 from wenan4,
   https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d
   and Goldbach-Proofs Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean.
   This variant uses beta 5, a finer Euler bound and new step certificates. -/
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace DoubleChen.PrimeSieve.Fine

/-!
The step values are in units of 1/10000. Only integer arithmetic is used
in the checks. Evaluation at a grid point with numerator s16 uses
the common denominator 10^9 * s16^2, with the argument s16 / 64.
-/
set_option maxRecDepth 4096
def certSA : List ℕ :=
  [ 18578, 18137, 17705, 17283, 16871, 16468, 16075, 15689, 15313, 14944, 14584, 14231, 13886, 13548, 13217, 12893,
    12576, 12266, 11961, 11663, 11371, 11085, 10805, 10530, 10260, 9996, 9737, 9483, 9234, 8989, 8749, 8514,
    8283, 8056, 7834, 7615, 7401, 7190, 6984, 6781, 6581, 6385, 6193, 6004, 5818, 5635, 5456, 5280,
    5106, 4936, 4768, 4604, 4442, 4282, 4125, 3971, 3820, 3670, 3524, 3379, 3237, 3097, 2959, 2824,
    2690, 2563, 2443, 2327, 2217, 2111, 2010, 1914, 1822, 1733, 1649, 1569, 1492, 1419, 1349, 1282,
    1218, 1157, 1099, 1043, 990, 939, 891, 845, 801, 759, 720, 682, 645, 611, 578, 547,
    517, 489, 462, 436, 412, 389, 367, 346, 326, 308, 290, 273, 257, 241, 227, 213,
    200, 188, 177, 166, 155, 145, 136, 127, 119, 111, 104, 97, 90, 84, 78, 73,
    68, 63, 58, 54, 50, 46, 42, 39, 36, 33, 30, 27, 25, 22, 20, 18,
    16, 14, 12, 11, 9, 8, 6, 5, 4, 3, 1, 0, 0, 0, 0, 0 ]

def certSB : List ℕ :=
  [ 9463, 9115, 8779, 8454, 8140, 7837, 7544, 7261, 6988, 6724, 6469, 6223, 5985, 5755, 5533, 5319,
    5111, 4911, 4718, 4532, 4351, 4177, 4009, 3847, 3691, 3540, 3394, 3253, 3117, 2986, 2860, 2738,
    2621, 2507, 2398, 2293, 2191, 2093, 1999, 1909, 1821, 1737, 1657, 1579, 1504, 1432, 1363, 1297,
    1233, 1172, 1114, 1058, 1004, 952, 903, 856, 811, 768, 726, 687, 650, 614, 580, 548,
    518, 489, 461, 435, 411, 387, 365, 344, 325, 306, 288, 271, 255, 240, 226, 212,
    199, 187, 176, 165, 155, 145, 136, 127, 119, 111, 104, 97, 90, 84, 79, 73,
    68, 63, 58, 54, 50, 46, 42, 39, 36, 33, 30, 27, 25, 22, 20, 18,
    16, 14, 12, 11, 9, 8, 6, 5, 4, 3, 1, 0, 0, 0, 0, 0 ]

def mkSteps (base8 : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [x] => if 0 < x then [(base8 + 1, x)] else []
  | x :: y :: rest =>
    (if y < x then [(base8 + 1, x - y)] else []) ++ mkSteps (base8 + 1) (y :: rest)

def stepsA : List (ℕ × ℕ) := mkSteps 128 certSA
def stepsB : List (ℕ × ℕ) := (160, 518) :: mkSteps 160 certSB
def evalLNum (steps : List (ℕ × ℕ)) (s16 : ℕ) : ℕ :=
  1984 * (500211712 - 1000 * s16 * s16) +
    (steps.map fun p =>
      if s16 < 2 * (p.1 + 32) then
        let num := 4004 * (p.1 + 32) * (p.1 + 32)
        let den := 1000 * s16 * s16
        if den ≤ num then 100 * p.2 * (num - den) else 0
      else 0).sum

def checkGrid (steps : List (ℕ × ℕ)) (base8 : ℕ) (S : List ℕ) : Bool :=
  (List.range S.length).all fun i =>
    let s16 := 2 * (base8 + i)
    let sval := S.getD i 0
    evalLNum steps s16 ≤ (1968000 + 100000 * sval) * s16 * s16

def checkTail (steps : List (ℕ × ℕ)) : Bool :=
  (List.range 16).all fun k =>
    let s16 := 4 * (144 + k)
    let m := k + 1
    let poly := 24576 + 48 * m * m - 1536 * m - m * m * m
    24576 * evalLNum steps s16 ≤ 1968000 * poly * s16 * s16

lemma cert_gridA_ok : checkGrid stepsB 128 certSA = true := by decide
lemma cert_gridB_ok : checkGrid stepsA 160 certSB = true := by decide
lemma cert_tailA_ok : checkTail stepsB = true := by decide
lemma cert_tailB_ok : checkTail stepsA = true := by decide

lemma cert_stepsA_sum : ∀ i < certSA.length,
    ((stepsA.filter fun p => 128 + i + 1 ≤ p.1).map Prod.snd).sum = certSA.getD i 0 := by
  decide

lemma cert_stepsB_sum : ∀ i < certSB.length,
    ((stepsB.filter fun p => 160 + i + 1 ≤ p.1).map Prod.snd).sum = certSB.getD i 0 := by
  decide

lemma cert_stepsB_all_sum :
    (stepsB.map Prod.snd).sum = 9981 := by decide

lemma cert_stepsA_le_72 : ∀ p ∈ stepsA, p.1 ≤ 288 := by decide
lemma cert_stepsB_le_72 : ∀ p ∈ stepsB, p.1 ≤ 288 := by decide


lemma upper_trunc : ((stepsA.filter fun p => 192 ≤ p.1).map Prod.snd).sum = 2824 := by decide
lemma lower_trunc : ((stepsB.filter fun p => 192 ≤ p.1).map Prod.snd).sum = 2738 := by decide

end DoubleChen.PrimeSieve.Fine
