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
From Huma Require Import HumaDutBus HumaDutLoadCore HumaDutMatchFtqRead
 HumaDutMatchFtqEdge HumaDutMatchFtqOrigin HumaDutMatchReplay
 HumaDutMatchF2BEdge HumaDutMatchF2BRead HumaDutMatchHold HumaDutMatchFront
 HumaDutMatchSource HumaDutPclenFront HumaDutPclenFifoRead
 HumaDutPclenFifoBus HumaDutPclenFifoEdge HumaDutPclenFifoOrigin HumaDutNpc.
Import MatchFront MatchFtqRead PclenFifoOrigin.
Module PclenShared.
(* Turn the physical fetch producer into a proof that its matching
   compressed-instruction flags were initialized. No second FIFO history
   or timing assumption is required. *)
Lemma written snapshots j q k :
  stored snapshots j q = Sent k -> PclenFifoEdge.initialized snapshots j q.
Proof.
  induction j as [|j IH];[discriminate|]. cbn [stored].
  destruct (MatchF2BEdge.writes (cycle snapshots j) q) eqn:W.
  - intro E. exists j. split;[lia|exact W].
  - intro E. destruct (IH E) as [h [A B]]. exists h. split;[lia|exact B].
Qed.
Lemma forward snapshots j k :
  transfer snapshots j = Sent k ->
  PclenFront.bypass (cycle snapshots j) = false ->
  PclenFifoEdge.initialized snapshots j (PclenFifoRead.head (cycle snapshots j)).
Proof.
  unfold transfer,PclenFront.bypass. intros T B. rewrite B in T.
  exact (written _ _ _ _ T).
Qed.
Lemma prepared env snapshots j k :
  allocation env snapshots j = Sent k -> ready snapshots j.
Proof.
  induction j as [|j IH]; cbn [allocation ready].
  - unfold PclenFront.live,MatchReplay.at_cycle,cycle,MatchHold.ready.
    destruct (LoadLogic.flag _ _);[apply forward|discriminate].
  - unfold PclenFront.live,MatchReplay.at_cycle,cycle,MatchHold.ready.
    destruct (LoadLogic.flag _ _);[apply forward|].
    destruct (LoadLogic.flag (env j) 2);[intros E _;exact (IH E)|discriminate].
Qed.
Lemma initialized env snapshots j q k :
  MatchSource.trace env snapshots j q = Sent k -> allocated snapshots j q.
Proof.
  induction j as [|j IH];[discriminate|]. cbn [MatchSource.trace allocated].
  unfold cycle,MatchReplay.at_cycle. destruct (MatchFtqEdge.writes _ _);
    [apply prepared|exact IH].
Qed.
Theorem sent env snapshots j i k :
  MatchSource.provenance_at env snapshots j i = Sent k -> source snapshots j i.
Proof. exact (initialized env snapshots j (ftq (cycle snapshots j) i) k). Qed.
Theorem fixed seed env snapshots j i k :
  DutTrace.legal seed env snapshots j -> (i<8)%nat ->
  MatchSource.provenance_at env snapshots j i = Sent k ->
  Bus.word (fst (snapshots j)) (Npc.rvc i) = 0.
Proof. intros L I T. exact (PclenFifoOrigin.fixed _ _ _ _ _ L I (sent _ _ _ _ _ T)). Qed.
Lemma latest env snapshots j q h :
  MatchFtqOrigin.last_write snapshots j q h ->
  MatchSource.trace env snapshots j q = allocation env snapshots h.
Proof.
  induction j as [|j IH];intros [K [W D]];[lia|].
  cbn [MatchSource.trace]. unfold cycle,MatchReplay.at_cycle in *.
  destruct (Nat.eq_dec h j) as [->|N];[now rewrite W|].
  rewrite (D j ltac:(lia)). apply IH. split;[lia|]. split;[exact W|]. intros;apply D;lia.
Qed.
Lemma from_front env snapshots j i h k :
  MatchFtqOrigin.last_write snapshots j (ftq (cycle snapshots j) i) h ->
  MatchFront.source env snapshots h = Some k ->
  MatchSource.provenance_at env snapshots j i = Sent k.
Proof.
  intros W F. unfold MatchSource.provenance_at. rewrite (latest _ _ _ _ _ W).
  unfold MatchFront.source in F. destruct (allocation _ _ _);[discriminate|].
  injection F as ->. reflexivity.
Qed.
End PclenShared.
