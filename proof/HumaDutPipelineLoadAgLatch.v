From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbBase.
From Huma Require Import HumaDutStqWrite HumaDutArbBus HumaDutCapture.

From Huma Require Import HumaDutReadZero HumaDutPrfEdge.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdPulse.
Import ReadZero ArbBus NpcDeepLdPulse.
From Huma Require Import HumaDutNpcDeepLdBundle HumaDutExLoadAgUpdate HumaDutLdOwnerHistory
 HumaDutNpcDeepRelay.
From Huma Require Import HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutPipelineLoadAgSum HumaDutPipelineAgPacket HumaDutPipelineAgState
 HumaDutStqFastTypeQPlain HumaDutPipelineLoadPaAccept HumaDutExLoadAgFinal.
Module PipelineLoadAgLatch.
Import NpcDeepLdBundle NpcDeepLdSample PipelineAgPacket PipelineLoadAgSum.
Definition bypass i:=Tap (nth i [333242;333048;332982;332906] 0) 32 None 650 (795+i).
Definition rs st i:=word st (nth i [333242;333048;332982;332906] 0).
Definition iq st i:=data st (lane i).
Definition imm st i:=StqWrite.cut (iq st i) 75 32.
Definition funct st i:=StqWrite.cut (iq st i) 114 3.
Definition ff i k:=Stq.Pin (k+29*Z.of_nat i) 849 (Z.to_nat(k-235972)+29*i)%nat.
Lemma cert i:(i<4)%nat -> let r:=lane i in let p:=config r in
 latch_at p (ff i 236320) 152 32 /\ latch_at p (ff i 236310) 63 32 /\ latch_at p (ff i 236308) 102 3 /\
 ArbBus.field (incoming p) 152 32=Some (Some (bypass i)) /\
 ArbBus.field (incoming p) 26 82=Some (Some (t (channel (route r)) 165 38)).
Proof. intros I. destruct i as [|[|[|[|i]]]];try lia;vm_compute;repeat constructor;discriminate. Qed.
Lemma latched st after i : (i<4)%nat -> PrfEdge.timing st after -> iqfire st (lane i)=true ->
 plus after i=(rs st i+imm st i) mod 2^32 /\ word after (code i)=funct st i.
Proof.
 intros B0 Tm. pose proof (belongs _ B0) as I. destruct Tm as (d&a&H&U&R&J&E). set (r:=lane i) in *. intro Push. unfold iqfire in Push.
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

 destruct (cert _ B0) as (C0&C1&C2&C3&C4). fold r p in C0,C1,C2,C3,C4.
 pose proof (slice d st _ 58 199 _ H C ltac:(lia) ltac:(lia) ltac:(lia) V0) as Q3.
 pose proof (slice d st _ 152 32 _ H A ltac:(lia) ltac:(lia) ltac:(lia) C3) as Q4.
 pose proof (slice d st _ 26 82 _ H A ltac:(lia) ltac:(lia) ltac:(lia) C4) as Q5.
 change (StqWrite.cut (val st (corrected p)) 58 199 = StqWrite.cut (word st (id (packet p))) 58 199) in Q3.
 change (StqWrite.cut (val st (incoming p)) 152 32 = rs st i) in Q4.
 change (StqWrite.cut (val st (incoming p)) 26 82 = StqWrite.cut (iq st i) 38 82) in Q5.
 pose proof (Capture.capture _ _ _ J E _ _ _ C0) as G.
 pose proof (Capture.capture _ _ _ J E _ _ _ C1) as D1.
 pose proof (Capture.capture _ _ _ J E _ _ _ C2) as D2.
 change (word after (base i)=StqWrite.cut (word st (id (load p))) 152 32) in G.
 change (word after (offs i)=StqWrite.cut (word st (id (load p))) 63 32) in D1.
 change (word after (code i)=StqWrite.cut (word st (id (load p))) 102 3) in D2.
 assert (W0:forall w b,58<=b -> 0<w -> b+w<=257 -> StqWrite.cut (word st (id (load p))) b w=StqWrite.cut (val st (incoming p)) b w).
 { intros w b B1 B2 B3. rewrite X0,<- (NpcDeepRelay.sub _ 58 199 b w ltac:(lia) B1 B2 B3),Q3,Y0.
   apply NpcDeepRelay.sub;lia. }
 unfold plus,imm,funct.
 rewrite G,D1,D2,!W0,Q4 by lia.
 rewrite <- (NpcDeepRelay.sub _ 26 82 63 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),
   <- (NpcDeepRelay.sub _ 26 82 102 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Q5.
 change (63-26) with (75-38). change (102-26) with (114-38).
 rewrite (NpcDeepRelay.sub _ 38 82 75 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),
   (NpcDeepRelay.sub _ 38 82 114 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 split;reflexivity.
Qed.
Theorem source init env s k q:
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) -> 0<=q<64 ->
 let st:=fst(s k) in let after:=fst(s(S k)) in ExLoadAgUpdate.accepted after q=true ->
 DutTrace.signal (env k) reset_n_id 1 1 /\ exists i,(i<4)%nat /\ iqfire st (lane i)=true /\
 iqrow st (lane i)=q /\ iqtag st (lane i)=LdOwnerHistory.provenance s (S k) q /\
 PipelineLoadPaAccept.va after q=(rs st i+imm st i) mod 2^32 /\
 snd(ExLoadAgFinal.source s (S k) q)=funct st i.
Proof.
 intros L N Q st after A.
 destruct (PipelineLoadAgSum.source _ _ _ _ _ L N ltac:(lia) Q A) as (i&I&G&E&V&F).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (PipelineAgState.request _ _ _ _ _ P I G) as (_&R&M&U&C).
 rewrite E in U,C. destruct (latched st after i I (PrfEdge.running _ _ _ _ P R) M) as [X Y].
 split;[exact R|]. exists i. split;[exact I|]. split;[exact M|]. split;[exact U|]. split;[exact C|].
 exact (conj (eq_trans V X) (eq_trans F Y)).
Qed.
End PipelineLoadAgLatch.
