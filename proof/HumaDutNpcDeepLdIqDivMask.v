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
Module NpcDeepLdIqDivMask.
Import ExDiv NpcDeepLdIqDeny.
Definition port (b:bool):= if b then 3%nat else 1%nat.
Definition source (b:bool):=if b then L 236820 849 848 else L 236704 849 732.
Definition data (b:bool):=if b then L 52862 23 735 else L 52790 23 731.
Definition mask (b:bool):=if b then L 56897 5 883 else L 56817 5 882.
Definition prior (b:bool):=if b then L 56898 23 749 else L 56818 23 746.
Definition chosen (b:bool):=if b then L 56905 325 150 else L 56825 325 127.
Definition next (b:bool):=if b then L 323944 329 417 else L 324030 329 396.
Definition bits st b:=word st (id (deps b)).
Definition initial_mask st b:=word st (StqFastTypeQBHeldMaskPort.deps (port b)).
Lemma connected b :
 atwidth (source b) 32 /\ atwidth (deps b) 32 /\ id (source b)=StqFastTypeQBHeldMaskPort.deps (port b) /\
 drives (L 53181 5 881) 32 (ExLoadBits.invert (RV.resize 32 (node 236992))) /\
 drives (mask b) 32 (ExLoadBits.invert (RV.resize 32 (node 236992))) /\
 drives (data b) 32 (ExLoadBits.both (op (source b)) (node 53181)) /\
 drives (prior b) 32 (ExLoadBits.both (op (deps b)) (op (mask b))) /\
 drives (chosen b) 32 (VExprCond (op (accept (lane b))) (op (data b)) (op (prior b))) /\
 drives (next b) 32 (keep 32 (op (chosen b))) /\ saves (deps b) 32 (next b).
Proof. destruct b;vm_compute;repeat constructor;discriminate. Qed.
Lemma filtered d st a m w k : observed d st -> 0<=k<32 ->
 StqFastTypeQBClear.cleared st k=false -> atwidth a 32 ->
 drives m 32 (ExLoadBits.invert (RV.resize 32 (node 236992))) ->
 drives w 32 (ExLoadBits.both (op a) (op m)) ->
 Z.testbit (word st (id w)) k=Z.testbit (word st (id a)) k.
Proof.
 intros H K C A M W.
 pose proof (ExLoadBits.drive d st H m 32 (ExLoadBits.invert (RV.resize 32 (node 236992))) _ ltac:(lia) M
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized d st 32 _ _ ltac:(lia)
       (ExLoadBits.from_good d st 32 (node 236992) _ (PhysicalPc.get d st H 236992 32 849 1020 ltac:(vm_compute;auto))))) k K) as X.
 pose proof (ExLoadBits.drive d st H w 32 _ _ ltac:(lia) W
   (ExLoadBits.conjunction d st 32 _ _ _ _
     (ExLoadBits.from_good d st 32 (op a) _ (PhysicalPc.get _ _ H _ _ _ _ A))
     (ExLoadBits.from_good d st 32 (op m) _ (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M)))) k K) as Y.
 unfold ExLoadBits.test in X,Y. unfold StqFastTypeQBClear.cleared in C. rewrite Y,X,C,andb_true_r. reflexivity.
Qed.
Lemma step init env s t b k :
 DutTrace.legal init env s (S t) -> 0<=k<32 ->
 flag (fst(s t)) PhysicalGuard.running=true -> StqFastTypeQBClear.cleared (fst(s t)) k=false ->
 Z.testbit (bits (fst(s(S t))) b) k=
 Z.testbit (if flag (fst(s t)) (id (accept (lane b))) then initial_mask (fst(s t)) b else bits (fst(s t)) b) k.
Proof.
 intros L K R C. destruct (connected b) as (A&B&F&M&N&D&P&U&V&W).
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
 - rewrite <-F. exact (filtered _ _ _ (ReadZero.L 53181 5 881) _ _ H K C A M D).
 - exact (filtered _ _ _ _ _ _ H K C B N P).
Qed.
End NpcDeepLdIqDivMask.
