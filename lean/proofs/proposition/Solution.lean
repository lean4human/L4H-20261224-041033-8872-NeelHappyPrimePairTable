import Target
import Exhaust
import Top
import Example

theorem wishpool_solution : wishpool_target_prop :=
  ⟨Neel.amount,(Neel.bit (by decide : 611953 < 611954)).mp (by decide +kernel),Neel.answer,
   by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
   by decide +kernel,by decide +kernel,Neel.smallGap.1,Neel.smallGap.2.1,
   Neel.between,Neel.yes,Neel.no,Neel.excluded⟩
