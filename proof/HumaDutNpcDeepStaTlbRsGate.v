From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutStqFastTypeAmoCompact.

From Huma Require Import HumaDutStqFastTypeQBWidthGate HumaDutPclenFifoBus.
Module NpcDeepStaTlbRsGate.
Import StqFastTypeAmoSlots StqFastTypeAmoCause StqFastTypeQBWidthGate.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sent i n : (i<4)%nat -> 123<=n<165 ->
 data st (fresh i) n <-> hit st (StqFastTypeAmoCompact.ports i) (n+3).
Proof.
 intros I M. destruct (input_port _ I) as [[V B] T]. unfold shifted in T.
 destruct (B165.field _ _ _) as [[a|]|] eqn:D;try discriminate.
 destruct (offset a) as [o|] eqn:O;try discriminate. rewrite andb_true_iff,!Z.eqb_eq in T.
 destruct T as [X R].
 pose proof (B165.slice d st _ 123 42 _ H V ltac:(lia) ltac:(lia) ltac:(lia) D) as Y.
 unfold B165.read,pick in Y. rewrite O,X,R in Y.
 unfold data,hit. rewrite (root_at _ I).
 replace (n+3) with (n-123+126) by lia. replace n with (n-123+123) at 1 by lia.
 rewrite <- (PclenFifoBus.cut _ 123 42 (n-123) ltac:(lia) ltac:(lia)),Y.
 rewrite <- (PclenFifoBus.cut _ 126 42 (n-123) ltac:(lia) ltac:(lia));reflexivity.
Qed.
Lemma written i n : (i<64)%nat -> 123<=n<165 ->
 hit st (StqFastTypeAmoWrite.ports i) n <->
 exists k,(k<8)%nat /\ dispatched st i k /\ data st (compact k) (n+3).
Proof.
 intros I N. rewrite (write _ _ H i n I ltac:(lia)). split.
 - intros (m&M&A&B). rewrite (sent _ _ M N),(compress _ _ H m (n+3) M ltac:(lia)) in B.
   destruct B as (k&K&Y&Z). exists k. split;[exact K|]. split;[exists m;tauto|exact Z].
 - intros (k&K&[m [M [A B]]]&Z). exists m. split;[exact M|]. split;[exact A|].
   rewrite (sent _ _ M N),(compress _ _ H m (n+3) M ltac:(lia)). exists k;tauto.
Qed.
End Logic.
End NpcDeepStaTlbRsGate.
