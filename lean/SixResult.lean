import CleanTransfer
import SixBridge

namespace JointChen
open Finset DoubleChen.PrimeSieve

/-- Both shifted values are squarefree, mutually coprime, have no
    prime factor at most N^(1/12), and each has at most six factors. -/
theorem six_uniform (hGRH : ProgressionGRH) :
    lower (fun N => (cleanAt 6 N).card) :=
  Transfer.from_weight 6 Pair.retainedSix
    (fun _ => sdiff_subset) (fun _ => Pair.six_subset)
    (div_pos smallMain_pos (by norm_num)) (Pair.retained_six_lower hGRH)

end JointChen
