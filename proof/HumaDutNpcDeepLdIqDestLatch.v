From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepLdLine HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdPulse HumaDutNpcBankCheck HumaDutResultCheck HumaDutExLoadAgPath.
Import ReadZero ArbBus NpcDeepLdLine NpcDeepLdPulse.
From Huma Require Import HumaDutNpcDeepLdBundle HumaDutExLoadAgSelect HumaDutExLoadAgUpdate
 HumaDutNpcDeepLdSignal HumaDutLdOwnerHistory HumaDutNpcDeepRelay.
From Huma Require Import HumaDutNpcDeepLdSample HumaDutNpcDeepLdIqDestSel.
Module NpcDeepLdIqDestLatch.
Import NpcDeepLdBundle NpcDeepLdSample.
Definition dest x:=Stq.id (ExLoadAgPath.rob x)-17.
Definition pin x:=Stq.Pin (dest x) 849 (Stq.ix (ExLoadAgPath.rob x)-17)%nat.
Lemma cert r: In r ports ->
 latch_at (config r) (pin (src r)) 184 7 /\
 ArbBus.field (incoming (config r)) 184 7=Some (Some (t (channel (route r)) 165 158)).
Proof. intros [<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat constructor;discriminate. Qed.
Theorem latched st after r : In r ports -> PrfEdge.timing st after -> iqfire st r=true ->
 word after (dest (src r))=StqWrite.cut (data st r) 158 7.
Proof.
 intros I (d&a&H&U&R&J&E) Push. unfold iqfire in Push.
 destruct (linked _ I) as [_ (_&_&_&_&D&_)].
 destruct (valid_port r I) as (A&B&C&M&F).
 destruct (pins r I) as (K&W&Z0&X&T&N&Y&V0&L0&L1&L2&L3).
 set (p:=config r) in *. rewrite K in M.
 pose proof (evaluate d st _ H A) as V. rewrite W in V.
 pose proof (evaluate d st _ H B) as P. rewrite Z0 in P.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as Q. rewrite Push in Q.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) Q V P) as T0.
 pose proof (WbBase.observed_pin d st _ 257 _ (proj2 T0)) as T1.
 assert (Y0:word st (id (packet p))=val st (incoming p)).
 { unfold word at 1. rewrite T1. reflexivity. }
 pose proof (driven d st _ _ _ _ true H R C ltac:(lia) F) as X0.

 destruct (cert _ I) as [C0 C1]. fold p in C0,C1.
 pose proof (slice d st _ 58 199 _ H C ltac:(lia) ltac:(lia) ltac:(lia) V0) as Q3.
 pose proof (slice d st _ 184 7 _ H A ltac:(lia) ltac:(lia) ltac:(lia) C1) as Q4.
 change (StqWrite.cut (val st (corrected p)) 58 199 = StqWrite.cut (word st (id (packet p))) 58 199) in Q3.
 change (StqWrite.cut (val st (incoming p)) 184 7 = StqWrite.cut (data st r) 158 7) in Q4.
 pose proof (Capture.capture _ _ _ J E _ _ _ C0) as G.
 change (word after (dest (src r))=StqWrite.cut (word st (id (load p))) 184 7) in G.
 rewrite G,X0,<- (NpcDeepRelay.sub _ 58 199 184 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Q3,Y0,
   (NpcDeepRelay.sub _ 58 199 184 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 exact Q4.
Qed.
Theorem origin init env s t q: DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in let after:=fst(s(S t)) in ExLoadAgUpdate.accepted after q=true ->
 DutTrace.signal (env t) reset_n_id 1 1 /\ exists r,In r ports /\ iqfire st r=true /\ iqrow st r=q /\
 iqtag st r=LdOwnerHistory.identity after q /\
 word after (dest (ExLoadAgSelect.selected after q))=StqWrite.cut (data st r) 158 7.
Proof.
 intros L Q st after Ac. destruct (NpcDeepLdIqDestSel.selected_port _ _ _ _ _ L Q Ac) as (r&I&[A B]&Y0).
 destruct (linked _ I) as [Y W]. unfold StqWrite.flag_of in A. rewrite Y in A.
 destruct (previous _ _ _ _ _ L W A) as [R P]. split;[exact R|].
 destruct (NpcDeepLdSample.latched st after r I (PrfEdge.running _ _ _ _ L R) P) as (T&M&F).
 exists r. split;[exact I|]. split;[exact P|]. fold after in Y0. rewrite <-T,<-M,<-Y0.
 split;[exact B|]. split;[rewrite Y0;exact (proj1 (ExLoadAgSelect.on_trace _ _ _ _ _ L Q Ac))|].
 exact (latched _ _ _ I (PrfEdge.running _ _ _ _ L R) P).
Qed.
End NpcDeepLdIqDestLatch.
