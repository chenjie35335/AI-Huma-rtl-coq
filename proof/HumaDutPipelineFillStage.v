From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSelect HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCapture HumaDutExLoadResponse HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.
From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.
Module PipelineFillStage.
Lemma witness (p f a b ok:bool): let same:=a && f && b in
 ((if p then (if same && negb ok then 1 else Z.b2z (f && negb same)) else 0)=?1)=true <->
 p=true /\ f=true /\ negb (same && ok)=true.
Proof. destruct p,f,a,b,ok;vm_compute;intuition congruence. Qed.
Lemma step init env s j:DutTrace.legal init env s (S j) ->
 let st:=fst(s j) in let aft:=fst(s(S j)) in
 (flag aft 271488=true <-> MatchDecodeBus.powered (env j)=true /\ held st) /\
 (held st -> word aft 271486=word st 185709).
Proof.
 intros L. cbv zeta.
 destruct drive as (A&B&C&D&E&F).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [R U]].
 pose proof (Capture.capture _ _ _ R U _ _ _ E) as V.
 pose proof (Capture.capture _ _ _ R U _ _ _ F) as W.
 change (word (fst(s(S j))) 271488=word (fst(s j)) 327400) in V.
 change (word (fst(s(S j))) 271486=word (fst(s j)) 328210) in W.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H T]].
 destruct incoming as (X&Y&Z0&_&_&_&O&D0&N&G&I&M).
 destruct status as (_&_&_&_&_&_&OK).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ OK)) as Q.
 pose proof (matched _ _ H) as S0.
 pose proof (logical _ _ H _ _ _ _ _ G S0 (PipelineRetryCause.invert _ _ H _ _ _ N Q)) as A1.
 pose proof (logical _ _ H _ _ _ _ _ M (tap_bit _ _ H _ _ _ Z0) (PipelineRetryCause.invert _ _ H _ _ _ I S0)) as A2.
 pose proof (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ D0 (logical _ _ H _ _ _ _ _ O S0 Q))) as A3.
 pose proof (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H T D ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))) as B1.
 assert (B2:Select.good d (fst(s j)) 1 (op snap) (Z.b2z (flag (fst(s j)) 185496 && negb (flag (fst(s j)) 271488 && flag (fst(s j)) 185496 && (word (fst(s j)) 271486=?word (fst(s j)) 185709))))).
 { split;[match goal with |- context [Z.b2z ?b] => destruct b;cbn [Z.b2z];lia end|exact A2]. }
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) C A1 ltac:(split;[lia|reflexivity]) B2) as B3.
 pose proof (ExLoadResponse.conditional _ _ H _ 26 _ _ _ _ _ 0 ltac:(lia) A A2 (PhysicalPc.get _ _ H _ _ _ _ X) ltac:(split;[lia|reflexivity])) as B4.
 pose proof (ExLoadResponse.conditional _ _ H _ 26 _ _ _ _ _ _ ltac:(lia) B A1 (PhysicalPc.get _ _ H _ _ _ _ Y) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A))) as B5.
 cbv [take input_line lff vff open_ ok present cur saved_line fill id p] in B1,B3,B4,B5,A3.
 rewrite B1,B3 in V. rewrite B5,B4 in W.
 unfold held. rewrite A3. split.
 - unfold flag at 1. rewrite V.
   apply witness.
 - intros [J K]. rewrite J in W,K.
   destruct (word (fst(s j)) 271486=?word (fst(s j)) 185709) eqn:T0;
   destruct (flag (fst(s j)) 271488),(flag (fst(s j)) 185245);
   cbn [andb negb] in W,K;try discriminate K;try exact W;
   apply Z.eqb_eq in T0;exact (eq_trans W T0).
Qed.
End PipelineFillStage.
