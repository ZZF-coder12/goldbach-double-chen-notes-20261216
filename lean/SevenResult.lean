import Seven
import MassBridge

namespace JointChen
open DoubleChen.PrimeSieve

/-- Conditional intermediate estimate for every admissible target. -/
theorem seven_uniform (hGRH : ProgressionGRH) :
    lower (fun N => (cleanAt 7 N).card) :=
  seven_from_weight (div_pos smallMain_pos (by norm_num)) (retained_lower hGRH)

end JointChen
