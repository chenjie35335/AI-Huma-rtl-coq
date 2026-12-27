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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.
Module Sequential.
Definition fetch env s j i :=
 MatchSource.instruction (MatchSource.group env s j i) (MatchFtqRead.lane (fst (s j)) i).
Lemma instruction start env s j i :
 DutTrace.legal start env s j -> (i<8)%nat ->
 FetchLine.instruction (fst (s j)) i=fetch env s j i.
Proof.
 intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (MatchFtqRead.read _ _ i H U I) as [Q [N W]].
 rewrite W. unfold fetch. refine (eq_trans _ (MatchSource.fetched _ _ _ _ _ L I)).
 exact (MatchFtqOrigin.replay _ _ _ _ _ _ L Q N).
Qed.
Definition linear env s j i :=
 let old:=fst (s j) in let st:=fst (s (S j)) in
 word st 208728=0 /\ word st 99521=0 /\ word old 89879=0 /\ Npc.ctl old i=false /\
 exists k,MatchSource.provenance_at env s j i=MatchFront.Sent k.
Theorem property24 start env s j :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
 (Priority.event (env j) (env (S j)) old i ->
   linear env s j i /\ SeqFetch.ordinary (fetch env s j i)) ->
 PhysicalEvent.passes st 24.
Proof.
 intros L old st i C. apply (NpcTrace.property24 _ _ _ _ L). intro E.
 destruct (C E) as [(I & N & F & B & k & K) O].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as S0.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcFetch.normal_fetch d st H A I N) as G.
 pose proof (SeqFetch.decoded _ _ _ _ L A I N) as T.
 unfold SeqFetch.taken in T. rewrite (instruction _ _ _ _ _ P S0),(SeqFetch.fallthrough _ _ O) in T.
 change (NpcTrace.correspondence old st i). unfold NpcTrace.correspondence.
 change (word st 208728=0) in I. change (word st 99521=0) in N.
 change (word old 89879=0) in F. change (Npc.ctl old i=false) in B. rewrite I,N,F,G,B.
 exact (conj T (PclenShared.fixed _ _ _ _ _ _ P S0 K)).
Qed.
Lemma noncontrol x : x mod 128=35 -> SeqFetch.ordinary x.
Proof.
 intro K. assert (D:LoadHistory.opcode x=x mod 128).
 { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
 unfold SeqFetch.ordinary. rewrite D,K. split;[intros ->;discriminate|].
 split;[intros ->;discriminate|]. repeat split;discriminate.
Qed.

Lemma suppressed start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 GprOrigin.get (GprOrigin.source s j i) GprOriginCert.Permit <> 1 ->
 RobMask.writes (fst (s j)) i=false.
Proof.
 intros L I E K. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct j as [|j].
 - destruct E as [_ [A _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & B & _).
   discriminate (Retire.unique _ _ _ _ _ A B).
 - apply (proj1 (GprCommit.suppressed _ _)).
   rewrite (GprOrigin.exact_destination _ _ _ _ _ P I).
   unfold GprOrigin.destination. rewrite (proj2 (Z.eqb_neq _ _) K). reflexivity.
Qed.
(* Ordinary stores and branches never write an architectural register.
   The 67th (zero-based) group additionally checks the DUT enable. *)
Theorem no_rd start env s j n :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
 (67<=n<=70)%nat ->
 (Priority.event (env j) (env (S j)) old i ->
  (fetch env s j i mod 128=35 \/ fetch env s j i mod 128=99) /\
  (n=67%nat -> GprOrigin.get (GprOrigin.source s j i) GprOriginCert.Permit <> 1)) ->
 PhysicalEvent.passes st n.
Proof.
 intros L old st i N K.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (ReadTrace.active_dec _ _ H) as [A|Z].
 - pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
   pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
   destruct (K E) as [F T].
   refine (NoWriteTrace.on_trace _ _ _ _ L _ n N _).
   + rewrite (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
     exact (NoWrite.store_branch _ F).
   + intros B _. exact (suppressed _ _ _ _ _ L I E (T B)).
 - apply Forall_forall. intros p P.
   apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Z)).
   apply in_concat. exists (nth n checker_ports []). split;[|exact P].
   apply nth_In. change (n<71)%nat. lia.
Qed.

End Sequential.
