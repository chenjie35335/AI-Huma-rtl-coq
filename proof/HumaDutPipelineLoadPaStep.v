From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutBus HumaDutStq HumaDutStqWrite HumaDutEdge HumaDutLdOwnerRead
 HumaDutLdOwnerPins HumaDutLdOwnerUpdate HumaDutExLoadAgPins HumaDutExLoadAgUpdate
 HumaDutExLoadArray.
Import Bus Stq StqWrite LdOwnerRead LdOwnerPins LdOwnerUpdate ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutPipelineLoadPaBus.

From Huma Require Import HumaDutPipelineLoadPaPins.

From Huma Require Import HumaDutPipelineLoadPaSelect HumaDutStqDataReg.
Module PipelineLoadPaStep.
Import PipelineLoadPaPins PipelineLoadPaSelect.
Definition registers st q:=(word st (ff q 8),word st (ff q 9)).
Definition result st q:=(word st (ff q 8) mod 2,word st (ff q 9) mod 2^32).
Definition item bits:=(cut bits 33 1,cut bits 1 32).
Lemma insert st q: hit st q=true -> item (selected st q)=(1,addr st q).
Proof.
 intro R. unfold selected,item. rewrite R. rewrite !cut_split by lia.
 change ((1,cut (grab st (tl q) 0 33) 1 32)=(1,addr st q)).
 unfold addr,grab. rewrite StqDataReg.nested by lia. reflexivity.
Qed.
Lemma unchanged st q: hit st q=false -> let t:=route q in
 item (selected st q)=(cut (word st (id (gate t))) 32 1,cut (word st (id (gate t))) 0 32).
Proof.
 intro R. unfold selected,item. rewrite R. rewrite !cut_split by lia.
 set (t:=route q). change ((cut (grab st (gate t) 0 33) 32 1,cut (grab st (gate t) 0 33) 0 32)=(cut (word st (id (gate t))) 32 1,cut (word st (id (gate t))) 0 32)).
 unfold grab. rewrite !StqDataReg.nested by lia. reflexivity.
Qed.
Theorem raw init env s j q:
 DutTrace.legal init env s (S j) -> 0<=q<64 ->
 let st:=fst(s j) in registers (fst(s(S j))) q=
 if allocated st q then (0,0)
 else if hit st q then (1,addr st q)
 else if accepted st q then (0,0) else result st q.
Proof.
 intros L B st.
 unfold registers. destruct (PipelineLoadPaBus.captured _ _ _ _ _ L B) as [P Q]. fold st in P,Q.
 rewrite P,Q. destruct (allocated st q) eqn:A;[reflexivity|].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (selected_wire _ _ _ _ _ J B A) as M. fold st in M. rewrite M.
 fold (item (selected st q)).
 destruct (hit st q) eqn:R;[exact (insert _ _ R)|].
 rewrite (unchanged _ _ R). pose proof (PipelineLoadPaBus.gate_bus _ _ _ _ _ J B A) as G.
 fold st in G. rewrite G. destruct (accepted st q).
 - unfold ag_bits. rewrite !cut_split by lia. reflexivity.
 - unfold old_bits. repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
   destruct (PipelineLoadPaBus.latch _ B) as [X [Y _]].
   rewrite !cut_zero,X,Y by lia. reflexivity.
Qed.
End PipelineLoadPaStep.
