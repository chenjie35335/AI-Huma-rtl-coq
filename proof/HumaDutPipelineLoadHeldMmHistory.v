From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmLatch
 HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmClock HumaDutStore.
Module PipelineLoadHeldMmHistory.
Import NativeStore NpcDeepLdIqS2Record.
Definition mm271545:=R (L 271545 874 293) (L 280430 642 891) (L 280440 643 810) (L 280441 648 142) (L 280456 649 219) (L 367445 2 572).
Definition mm271544:=R (L 271544 874 292) (L 280529 743 262) (L 280454 744 535) (L 280455 750 22) (L 280463 754 165) (L 367452 2 579).
Definition mm271549:=R (L 271549 874 297) (L 280439 642 894) (L 280452 643 813) (L 280453 648 145) (L 280462 649 222) (L 367451 2 578).
Lemma checked:ok mm271545 3 /\ ok mm271544 1 /\ ok mm271549 1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma positive init env s p:DutTrace.legal init env s p -> MatchDecodeBus.powered (env p)=true -> (0<p)%nat.
Proof.
 destruct p;[|lia]. intros (m&i&o&r&_&_&_&_&_&[_ Z]&_) P.
 change (sfind 2 (env O)=value 1 0) in Z. unfold MatchDecodeBus.powered,flag,word in P. rewrite Z in P. discriminate.
Qed.
Definition issue (s:nat->IFF) u p:=(u<p)%nat /\ flag (fst(s u)) 194016=true /\
 forall r,(u<r<p)%nat -> flag (fst(s r)) 194012=false.
Lemma busy init env s p:DutTrace.legal init env s p -> (0<p)%nat ->
 flag (fst(s p)) 271544=true ->
 exists u,issue s u p /\ word (fst(s p)) 271545=word (fst(s u)) 157109 /\
 word (fst(s p)) 271549=word (fst(s u)) 157125.
Proof.
 induction p as [|p IH];[lia|]. intros L Pos B. pose proof (DutEdge.previous _ _ _ _ L) as M.
 destruct checked as [A[C D]].
 pose proof (transfer _ _ _ _ _ 3 L ltac:(lia) A) as X.
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) C) as Y.
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) D) as Z.
 cbv [mm271545 mm271544 mm271549 old fresh id] in X,Y,Z.
 unfold flag in B. rewrite Y in B. destruct (MatchDecodeBus.powered (env p)) eqn:P;[|discriminate].
 destruct (Frame.at_edge _ _ _ _ M) as [d H].
 destruct (PipelineLoadHeldMmGates.gates _ _ H) as [_ [E F]].
 destruct (PipelineLoadHeldMmLatch.selected _ _ _ _ M P) as [R S0]. rewrite X,Z,R,S0.
 destruct (PipelineLoadHeldMmBusy.selected _ _ _ _ M B) as [U|U].
 - rewrite (E U). exists p. split;[split;[lia|split;[exact U|intros;lia]]|split;reflexivity].
 - rewrite (F U).
   destruct (IH M (positive _ _ _ _ M P) U) as [u [[T [I J]] W]].
   exists u. split;[|exact W]. split;[lia|split;[exact I|]].
   intros r Tr. destruct (Nat.eq_dec r p) as [->|N];[exact (F U)|apply J;lia].
Qed.
Theorem read init env s p:DutTrace.legal init env s (S(S p)) ->
 flag (fst(s(S(S p)))) 268369=true -> flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 exists u,issue s u p /\ flag (fst(s u)) 157125=false /\ word (fst(s p)) 271545=word (fst(s u)) 157109.
Proof.
 intros L F A W. pose proof (DutEdge.previous _ _ _ _ L) as M.
 pose proof (DutEdge.previous _ _ _ _ M) as N.
 destruct (Frame.at_edge _ _ _ _ N) as [d H].
 pose proof (proj1 (PipelineLoadHeldMmClock.stages _ _ _ _ L F)) as S0.
 pose proof (proj1 (PipelineLoadHeldMmGates.gates _ _ H) (PipelineLoadHeldMmDone.selected _ _ _ _ N S0 A)) as B.
 destruct PipelineLoadHeldMmClock.checked as [_ [C [_ D]]].
 pose proof (transfer _ _ _ _ _ 1 L ltac:(lia) C) as X.
 pose proof (transfer _ _ _ _ _ 1 M ltac:(lia) D) as Y.
 cbv [PipelineLoadHeldMmClock.mm268369 PipelineLoadHeldMmClock.mm271547 old fresh id] in X,Y.
 unfold flag in F. rewrite X in F. destruct (MatchDecodeBus.powered (env(S p)));[|discriminate].
 rewrite Y in F. destruct (MatchDecodeBus.powered (env p)) eqn:P;[|discriminate].
 destruct (busy _ _ _ _ N (positive _ _ _ _ N P) B) as [u [U [V T]]].
 exists u. split;[exact U|]. split;[unfold flag;rewrite <-T;exact W|exact V].
Qed.
End PipelineLoadHeldMmHistory.
