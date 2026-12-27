From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdWrite.
From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQDecoded HumaDutLdOwnerClass
 HumaDutStqFastTypeQOrigin.

From Huma Require Import HumaDutPc HumaDutEdge HumaDutStqFastTypeQBDBound HumaDutStqFastTypeQBDGate
 HumaDutStqWrite HumaDutGprPermit HumaDutGprPermitFlow HumaDutMatchDiagTrace
 HumaDutStqFastTypeQBStdCause.
Module NpcDeepLdIqStdWrite.
Import StqFastTypeQBStdSlots StqFastTypeQBStdCause.
Lemma packet d st i : observed d st -> (i<8)%nat -> data st (compact i) 129 -> Z.testbit (word st (line i)) 0=true.
Proof.
 intros H I M. destruct (lane _ I) as [[V B] T]. unfold two in T.
 destruct (B165.field _ _ _) as [[a|]|] eqn:D;try discriminate.
 destruct (offset a) as [o|] eqn:O;try discriminate. apply Z.eqb_eq in T.
 pose proof (B165.slice d st _ 129 2 _ H V ltac:(lia) ltac:(lia) ltac:(lia) D) as Y.
 unfold B165.read,pick,StqWrite.cut in Y. rewrite O,T in Y.
 pose proof (f_equal (fun z=>Z.testbit z 0) Y) as Z.
 cbv beta in Z. rewrite MatchDiagTrace.slice_bits in Z by lia.
 exact (eq_trans (eq_sym Z) M).
Qed.

Lemma clear init env s j i : DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s(S j)) in (StqFastTypeQOrigin.kind st i=6 \/ StqFastTypeQOrigin.kind st i=18) ->
 Z.testbit (word st (line i)) 0=false.
Proof.
 intros L I st K. destruct (links _ I) as (E&F&A&B&C).
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (tap_bit _ _ H _ _ _ A) as X.
 pose proof (tap_bit _ _ H _ _ _ B) as Y.
 pose proof (LdOwnerClass.eq5 d st H _ _ 18 (proj1 (StqFastTypeQDecoded.checked i I)) ltac:(lia)
    (proj1 (StqFastTypeQIssue.checked _ I))) as U.
 rewrite <- (proj1 (StqFastTypeQDecoded.links st _ I)) in U.
 assert (G:rd d st (id (raw i))=value 2 (if StqFastTypeQOrigin.kind st i=?18 then 2 else 2*Z.b2z (flag st (id (high i))))).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   unfold ev,op,join,RV.resize,RV.cast,node. cbn [evalExpr].
   unfold PhysicalGuard.read in U,X,Y. rewrite U,X,Y.
   destruct K as [K|K].
   - assert (N:GprPermitFlow.rb st i=0).
     { unfold st. rewrite (GprPermitFlow.latchR _ _ _ _ _ L I).
       apply (GprPermit.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I). left.
       exact (StqFastTypeQIssue.opcode _ _ _ _ _ L I K). }
     assert (M:GprPermitFlow.ren i=id (low i)) by (do 8 (destruct i;[reflexivity|]);lia).
     change (StqWrite.cut (word st (GprPermitFlow.ren i)) 0 1=0) in N.
     rewrite M,StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ B))) in N by lia.
     rewrite K. unfold flag. rewrite N. destruct (_=?1);reflexivity.
   - rewrite K. destruct (flag st (id (low i))),(flag st (id (high i)));reflexivity. }
 pose proof (Stq.result _ _ H (Stq.Pin (id (raw i)) (ReadZero.page (raw i)) (idx (raw i))) _ _ _ C G) as L1.
 cbn [Stq.id] in L1. rewrite <- E,L1. destruct (_=?18),(flag _ _);reflexivity.
Qed.
Lemma writing init env s j i :
 DutTrace.legal init env s (S j) -> (i<16)%nat ->
 let st:=fst(s(S j)) in hit st (StqFastTypeQBStdWrite.ports i) 126 -> False.
Proof.
 intros L I st W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (proj1 (StqFastTypeQBDGate.upper d st H i 126 I ltac:(lia)) W) as (m&M&D&V).
 destruct (StqFastTypeQBDBound.issue d st _ _ H M D) as (_&_&K&_).
 pose proof (packet d st _ H M V) as Z. unfold st in Z. rewrite (clear _ _ _ _ _ L M K) in Z. discriminate.
Qed.
End NpcDeepLdIqStdWrite.
