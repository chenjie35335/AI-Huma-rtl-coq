From Coq Require Import List.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataMatch.
Import StqDataRows StqDataMatch.
Lemma checked_port0 : tested 0 src0 hit0 (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
