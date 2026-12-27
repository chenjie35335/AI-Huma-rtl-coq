From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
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

From Huma Require Import HumaDutExDiv.

From Huma Require Import HumaDutExDivTrace.

From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeQBClear
 HumaDutStqFastTypeQBHeldMaskPort.
From Huma Require Import HumaDutNpcDeepLdIqDeny HumaDutStqFastTypeQBHeldBefore
 HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutNpcDeepLdIqDivMask HumaDutPipelineWakeInput HumaDutStqFastTypeQBHeldMaskEdge
 HumaDutPipelineWakeDivIssue HumaDutExAluEnable.
From Huma Require Import HumaDutPrfEdge.
Module PipelineWakeBits.
Import ExDiv NpcDeepLdIqDeny NpcDeepLdIqDivMask.
Lemma filtered d st a m w k : observed d st -> 0<=k<32 ->
 atwidth a 32 ->
 drives m 32 (ExLoadBits.invert (RV.resize 32 (node 236992))) ->
 drives w 32 (ExLoadBits.both (op a) (op m)) ->
 Z.testbit (word st (id w)) k=Z.testbit (word st (id a)) k && negb (StqFastTypeQBClear.cleared st k).
Proof.
 intros H K A M W.
 pose proof (ExLoadBits.drive d st H m 32 (ExLoadBits.invert (RV.resize 32 (node 236992))) _ ltac:(lia) M
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
       (ExLoadBits.from_good d st 32 (node 236992) _ (PhysicalPc.get d st H 236992 32 849 1020 ltac:(vm_compute;auto))))) k K) as X.
 pose proof (ExLoadBits.drive d st H w 32 _ _ ltac:(lia) W
   (ExLoadBits.conjunction d st 32 _ _ _ _
     (ExLoadBits.from_good d st 32 (op a) _ (PhysicalPc.get _ _ H _ _ _ _ A))
     (ExLoadBits.from_good d st 32 (op m) _ (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M)))) k K) as Y.
 unfold ExLoadBits.test in X,Y. unfold StqFastTypeQBClear.cleared. rewrite Y,X. reflexivity.
Qed.
Lemma step init env s t b k :
 DutTrace.legal init env s (S t) -> 0<=k<32 ->
 flag (fst(s t)) PhysicalGuard.running=true ->
 Z.testbit (bits (fst(s(S t))) b) k=
 Z.testbit (if flag (fst(s t)) (id (accept (lane b))) then initial_mask (fst(s t)) b else bits (fst(s t)) b) k && negb (StqFastTypeQBClear.cleared (fst(s t)) k).
Proof.
 intros L K R. destruct (connected b) as (A&B&F&M&N&D&P&U&V&W).
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&T&_&Y).
 unfold ExDivTrace.st in H,T,Y.
 pose proof (DutEdge.previous _ _ _ _ L) as Q.
 pose proof (NpcDeepLifeWait.power _ _ _ _ Q (StqFastTypeQBHeldBefore.power _ _ _ _ Q R)) as Z.
 assert (G:ExDivTrace.rst env t=true) by (unfold ExDivTrace.rst,flag,word;rewrite (proj2 Z);reflexivity).
 rewrite G in Y.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ U ltac:(lia)
    (tap_bit _ _ H (id (accept (lane b))) (page (accept (lane b))) (idx (accept (lane b))) ltac:(destruct b;vm_compute;auto))
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ P))) as X.
 unfold bits,initial_mask. rewrite (ExDiv.capture_reset _ _ H _ true _ _ _ _ _ T Y W V ltac:(lia) (proj1 X) (proj2 X)).
 destruct (flag _ (id (accept (lane b)))).
 - rewrite <-F. exact (filtered _ _ _ (ReadZero.L 53181 5 881) _ _ H K A M D).
 - exact (filtered _ _ _ _ _ _ H K B N P).
Qed.
Lemma slot st after b k :
 PrfEdge.timing st after -> 0<=k<32 ->
 Z.testbit (initial_mask after b) k=
 (if flag st (id (ExAluEnable.fire (PipelineWakeInput.socket b))) then Z.testbit (PipelineWakeDivIssue.bits st (port b)) k
 else Z.testbit (initial_mask st b) k) && negb (StqFastTypeQBClear.cleared st k).
Proof.
 intros T K.
 destruct (StqFastTypeQBHeldMaskPort.all (port b) ltac:(destruct b;unfold port;lia)) as (p&a&f&t&x&m&l&V&_&F&_&_&X&C&D&E&_).
 pose proof (StqFastTypeQBHeldMaskEdge.latched _ _ _ _ _ _ T C D _ _ _ E K) as A.
 rewrite F,X in A. destruct b;exact A.
Qed.
End PipelineWakeBits.
