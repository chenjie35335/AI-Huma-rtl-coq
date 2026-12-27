From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutInput HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutArbKill HumaDutCsrIrq HumaDutExDiv.
From Huma Require Import HumaDutStqFastTypeQBHeldFirst.

From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDeny HumaDutExDivTrace.
From Huma Require Import HumaDutNpcDeepMaskBase.
Module PipelineWakeHold.
Import PipelineWakeInput ExDiv NpcDeepLdIqDeny.
Lemma agrees d st x y : observed d st ->
 (forall i,0<=i<32 -> Z.testbit x i=Z.testbit y i) ->
 Z.land x (word st 165934)=Z.land y (word st 165934).
Proof.
 intros H A. rewrite (NpcDeepMaskBase.decode _ _ H).
 pose proof (proj1 (PhysicalPc.get d st H 236989 5 849 1017 ltac:(vm_compute;auto))) as B.
 apply Z.bits_inj. intro i. rewrite !Z.land_spec.
 destruct (Z.eq_dec i (word st 236989)) as [->|N].
 - now rewrite A by exact B.
 - rewrite Z.pow2_bits_false by lia. now rewrite !andb_false_r.
Qed.
Lemma continued init env s j c a b h r :
 DutTrace.legal init env s (S j) -> checks c ->
 flag (fst(s j)) PhysicalGuard.running=true ->
 atwidth a 1 -> drives h 1 (la (op a) (op b)) ->
 drives b 1 (VExprUniOp VUniNot (op r)) ->
 drives r 1 (VExprUniOp VUniNot (op (busy_d c))) ->
 flag (fst(s j)) (id a)=true -> flag (fst(s(S j))) (id (busy c))=true -> flag (fst(s j)) (id h)=true.
Proof.
 intros L (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&G&_&_&_&_&Y&_&Z) R A B D E T I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [F|[J F]].
 { destruct (DutInput.at_edge _ _ _ _ P) as [d [H [X W]]].
   unfold flag,word in R. rewrite (proj2 (Retire.reset_path _ _ false H (eq_trans (X _ _ _ Retire.reset_row) (proj2 F)))) in R. discriminate. }
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&Q&_&W).
 assert (X:ExDivTrace.rst env j=true) by (unfold ExDivTrace.rst,flag,word;rewrite (proj2 F);reflexivity).
 rewrite X in W. unfold ExDivTrace.st in H,Q,W.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ G)) as K.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (ArbKill.invert _ _ H _ _ _ _ _ E K)) as V.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ B (tap_bit _ _ H _ _ _ A) V)),T,negb_involutive,andb_true_l.
 unfold flag in I. rewrite (ExDiv.capture_reset _ _ H _ true _ _ _ _ (Z.b2z (flag (fst(s j)) (id (busy_d c)))) Q W Z Y ltac:(lia)
   ltac:(destruct (flag (fst(s j)) (id (busy_d c)));cbn;lia) K) in I.
 destruct (flag (fst(s j)) (id (busy_d c)));[reflexivity|discriminate].
Qed.
Lemma kept init env s j b : DutTrace.legal init env s (S j) ->
 flag (fst(s j)) PhysicalGuard.running=true ->
 flag (fst(s j)) (id (en (lane b)))=true -> flag (fst(s(S j))) (id (busy (lane b)))=true ->
 flag (fst(s j)) (id (ExAluEnable.held (socket b)))=true.
Proof.
 intros L R E B. destruct b.
 - exact (continued _ _ _ _ _ (ReadZero.L 52861 296 99) (ReadZero.L 52865 352 189) (ReadZero.L 52866 355 268) (ReadZero.L 56906 348 236)
    L checked1 R ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) E B).
 - exact (continued _ _ _ _ _ (ReadZero.L 52789 296 95) (ReadZero.L 52793 352 187) (ReadZero.L 52794 355 266) (ReadZero.L 56826 348 233)
    L checked0 R ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) E B).
Qed.
End PipelineWakeHold.
