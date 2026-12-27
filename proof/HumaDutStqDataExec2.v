From Huma Require Import HumaDutStqDataStage.
Import StqDataStage.
Lemma checked_exec2 : cert p2.
Proof. vm_compute. repeat constructor;discriminate. Qed.
