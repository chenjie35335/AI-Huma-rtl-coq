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
Module NpcDeepLdSample.
Import NpcDeepLdBundle.
Definition data st r:=word st (id (channel (route r))).
Definition iqtag st r:=(StqWrite.cut (data st r) 19 7 mod 128,StqWrite.cut (data st r) 5 1 mod 2).
Definition iqrow st r:=StqWrite.cut (data st r) 6 6.
Definition iqfire st r:=flag st (id (push (route r))).
Definition iqfun st r:=StqWrite.cut (data st r) 114 3.
Theorem latched st after r : In r ports -> PrfEdge.timing st after -> iqfire st r=true ->
 word after (Stq.id (position r))=iqrow st r /\
 ExLoadAgSelect.packet after (src r)=iqtag st r /\ ExLoadAgSelect.funct after (src r)=iqfun st r.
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
 pose proof (slice d st _ 0 26 _ H C ltac:(lia) ltac:(lia) ltac:(lia) Y) as Q1.
 pose proof (slice d st _ 0 26 _ H A ltac:(lia) ltac:(lia) ltac:(lia) T) as Q2.
 pose proof (slice d st _ 58 199 _ H C ltac:(lia) ltac:(lia) ltac:(lia) V0) as Q3.
 pose proof (slice d st _ 26 82 _ H A ltac:(lia) ltac:(lia) ltac:(lia) N) as Q4.
 change (StqWrite.cut (val st (corrected p)) 0 26 = StqWrite.cut (word st (id (packet p))) 0 26) in Q1.
 change (StqWrite.cut (val st (incoming p)) 0 26 = StqWrite.cut (data st r) 0 26) in Q2.
 change (StqWrite.cut (val st (corrected p)) 58 199 = StqWrite.cut (word st (id (packet p))) 58 199) in Q3.
 change (StqWrite.cut (val st (incoming p)) 26 82 = StqWrite.cut (data st r) 38 82) in Q4.
 assert (low:forall x o w,latch_at p x o w -> 0<=o -> 0<w -> o+w<=26 ->
   word after (Stq.id x)=StqWrite.cut (data st r) o w).
 { intros x o w L D1 D2 D3. pose proof (Capture.capture _ _ _ J E _ _ _ L) as G.
   unfold Capture.sample,Capture.shifted in G. cbn [t offset size] in G. rewrite andb_false_r in G.
   change (word after (Stq.id x)=StqWrite.cut (word st (id (load p))) o w) in G.
   rewrite G,X0,<- (NpcDeepRelay.sub _ 0 26 o w ltac:(lia) ltac:(lia) D2 ltac:(lia)),Q1,Y0,Q2.
   apply NpcDeepRelay.sub;lia. }
 unfold ExLoadAgSelect.packet,iqtag. split;[exact (low _ _ _ L0 ltac:(lia) ltac:(lia) ltac:(lia))|].
 rewrite (low _ _ _ L1 ltac:(lia) ltac:(lia) ltac:(lia)),(low _ _ _ L2 ltac:(lia) ltac:(lia) ltac:(lia)).
 split;[reflexivity|]. pose proof (Capture.capture _ _ _ J E _ _ _ L3) as G.
 change (ExLoadAgSelect.funct after (src r)=StqWrite.cut (word st (id (load p))) 102 3) in G.
 rewrite G,X0,<- (NpcDeepRelay.sub _ 58 199 102 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Q3,Y0,
   (NpcDeepRelay.sub _ 58 199 102 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),
   <- (NpcDeepRelay.sub _ 26 82 102 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Q4.
 exact (NpcDeepRelay.sub _ 38 82 114 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Theorem origin init env s t q: DutTrace.legal init env s (S t) -> 0<=q<64 ->
 let st:=fst(s t) in let after:=fst(s(S t)) in ExLoadAgUpdate.accepted after q=true ->
 DutTrace.signal (env t) reset_n_id 1 1 /\ exists r,In r ports /\ iqfire st r=true /\ iqrow st r=q /\
 iqtag st r=LdOwnerHistory.identity after q /\ ExLoadAgUpdate.f3 after q=iqfun st r.
Proof.
 intros L Q st after Ac. destruct (NpcDeepLdSignal.on_trace _ _ _ _ _ L Q Ac) as (r&I&[A B]&C&D).
 destruct (linked _ I) as [Y W]. unfold StqWrite.flag_of in A. rewrite Y in A.
 destruct (previous _ _ _ _ _ L W A) as [R P]. split;[exact R|].
 destruct (latched st after r I (PrfEdge.running _ _ _ _ L R) P) as (T&M&F).
 exists r. split;[exact I|]. split;[exact P|]. rewrite <-T,<-M,<-F. exact (conj B (conj C D)).
Qed.
End NpcDeepLdSample.
