From Huma Require Import HumaDutStqStaStage.
Import StqStaStage.
Lemma checked_sta2 : cert p2.
Proof. vm_compute. repeat constructor;discriminate. Qed.
