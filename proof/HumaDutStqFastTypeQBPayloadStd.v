From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus HumaDutStqWrite.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.

From Huma Require Import HumaDutStqDataRows HumaDutStqDataSelect HumaDutStqDataSource
 HumaDutStqDataIssue HumaDutStqDataStage.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.

From Huma Require Import HumaDutPipelineExec HumaDutStqDataReg.
Module StqFastTypeQBPayloadStd.

Import StqFastTypeQBPayloadAge StqDataRows StqDataSource StqDataStage StqDataSelect StqDataIssue.
Definition port_id p:=packet_id (tag (lane p)).
Definition issued_word st p:=word st (id (uop (lane p))).
Definition row p a o w := row_at cells (pg a) (ix a)=Some (RV.Eqn (id a) w true None
    (RV.resize w (StqUpdate.slice (next (lane p)) 257 o w))).
Definition identity (s:nat->IFF) j i k p :=
 cut (issued_word (fst (s k)) p) 13 6=qid s j i /\
 cut (issued_word (fst (s k)) p) 19 7=rob s j i.
Definition atom (s:nat->IFF) k p:=cut (issued_word (fst (s k)) p) 127 1.
Lemma pins p : supported p ->
 row p (slot_id (port_id p)) 13 6 /\ row p (rob_id (port_id p)) 19 7 /\
 row p (rmw (tag (lane p))) 110 1.
Proof. intros [<-|[<-|[<-|[]]]];vm_compute;repeat split;reflexivity. Qed.
Ltac fields :=
  cbv [contents len previous plain part StqUpdate.read_field pick key Bus.offset];
  repeat (rewrite cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Z.double Z.succ_double Z.pred_double Pos.pred_double Pos.add Pos.add_carry Pos.succ]).

Lemma map_fields st p :
 let c:=contents st (packet (lane p)) in let x:=word st (id (picked (lane p))) in
 let a:=contents st (issue (lane p)) in let y:=issued_word st p in
 cut c 13 6=cut x 13 6 /\ cut c 19 7=cut x 19 7 /\ cut c 110 1=cut x 110 1 /\
 cut a 13 6=cut y 13 6 /\ cut a 19 7=cut y 19 7 /\ cut a 110 1=cut y 127 1.
Proof.
 cbv zeta. unfold issued_word,StqDataStage.issue,StqDataStage.packet.
 repeat split;fields.
 - exact (StqDataReg.nested (word st (id (picked (lane p)))) 0 26 13 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (StqDataReg.nested (word st (id (picked (lane p)))) 0 26 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (StqDataReg.nested (word st (id (picked (lane p)))) 58 199 52 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (StqDataReg.nested (word st (id (uop (lane p)))) 0 26 13 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (StqDataReg.nested (word st (id (uop (lane p)))) 0 26 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 - exact (StqDataReg.nested (word st (id (uop (lane p)))) 125 3 2 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).

Qed.
Lemma latch start env s k p :
 DutTrace.legal start env s (S k) -> supported p -> send_at env s k p ->
 let st:=fst (s k) in let after:=fst (s (S k)) in let y:=issued_word st p in
 word after (id (slot_id (port_id p)))=cut y 13 6 /\
 word after (id (rob_id (port_id p)))=cut y 19 7 /\
 word after (id (rmw (tag (lane p))))=atom s k p.
Proof.
 intros L P [G U] st after y.
 destruct (pins p P) as [E [F M]].
 destruct (proj1 (StqDataIssue.checked _ P)) as (_&A&N&B&C&D&R&S&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J W]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H I]].
 unfold MatchDecodeBus.powered in I. rewrite G in I. fold st in H,I,U.
 destruct (PipelineExec.select_packet _ _ (advance (lane p)) (picked (lane p)) (next (lane p))
    (issue (lane p)) (hold (lane p)) (packet (lane p)) 257 true H A B C D eq_refl eq_refl eq_refl ltac:(lia) R S I)
    as [V Z]. rewrite U in V.
 destruct (map_fields st p) as (A1&A2&A3&B1&B2&B3).
 rewrite (PipelineExec.latch _ st after _ _ 257 13 6 J W ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) N E),
  (PipelineExec.latch _ st after _ _ 257 19 7 J W ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) N F),
  (PipelineExec.latch _ st after _ _ 257 110 1 J W ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) N M),
  Z,A1,A2,A3,V,B1,B2,B3. repeat split.
Qed.
Theorem issued start env s j i k p :
 DutTrace.legal start env s (S k) -> supported p -> send_at env s k p ->
 tags s j i k p -> identity s j i k p /\
 (flag_of (fst (s (S k))) (rmw (tag (lane p)))=false <-> atom s k p=0).
Proof.
 intros L P T X. destruct (latch _ _ _ _ _ L P T) as (A&B&C).
 split.
 - unfold identity. rewrite <-A,<-B. exact X.
 - unfold flag_of,flag. rewrite C. unfold atom,cut.
   pose proof (bitSlice_bounds 127 (127+1) (issued_word (fst (s k)) p)) as D.
   change (0<=bitSlice (issued_word (fst (s k)) p) 127 (127+1)<2) in D. rewrite Z.eqb_neq;lia.
Qed.
End StqFastTypeQBPayloadStd.
