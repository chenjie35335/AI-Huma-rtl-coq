From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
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

From Huma Require Import HumaDutCapture HumaDutExLoadResponse HumaDutMatchDecodeBus.

From Huma Require Import HumaDutRobFlags HumaDutReclaim.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutPipelineFillPending.
Import PipelineFillPending.
From Huma Require Import HumaDutPipelineFillDispatch HumaDutMatchFtqLogic.
Import PipelineFillDispatch.
From Huma Require Import HumaDutPipelineFillFlow.
Import PipelineFillFlow.
From Huma Require Import HumaDutPipelineFillOne HumaDutPipelineFillStageBus.
Import PipelineFillStageBus.
Module PipelineFillPost.
Definition active st:=flag st 268510=true /\ flag st 268506=true /\ word st 268507=0.
Lemma clocked init env s j:DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true -> (exists b,word (fst(s j)) (id value_d)=parts 12 b 4 621) ->
 active (fst(s(S j))).
Proof.
 intros L P [b X].
 destruct layout as (A&B&C&D&E&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ A) as V.
 pose proof (Capture.capture _ _ _ H U _ _ _ B) as W.
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as M.
 change (word (fst(s(S j))) 268510=StqWrite.cut (word (fst(s j)) (id stg)) 624 1) in V.
 change (word (fst(s(S j))) 268506=StqWrite.cut (word (fst(s j)) (id stg)) 623 1) in W.
 change (word (fst(s(S j))) 268507=StqWrite.cut (word (fst(s j)) (id stg)) 621 2) in M.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [G R]].
 pose proof (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ G R D ltac:(lia) (PhysicalPc.get _ _ G _ _ _ _ (width_of _ _ _ E))) as T.
 rewrite P,X in T. unfold active,flag. rewrite V,W,M,T,!StqWrite.cut_split by lia.
 repeat split;reflexivity.
Qed.
Section Signals.
Variables d st:State.
Hypothesis H:observed d st.
Lemma bus:word st (id value_d)=(if flag st (id dispatch) then word st (id post) else word st (id prebus)).
Proof.
 destruct layout as (_&_&_&_&D&P&G&_).
 destruct PipelineFillDispatch.pins as (_&_&_&_&_&_&A&_).
 exact (ExLoadResponse.conditional _ _ H _ 625 _ _ _ _ _ _ ltac:(lia) D
  (tap_bit _ _ H _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G)) (PhysicalPc.get _ _ H _ _ _ _ P)).
Qed.
Lemma launch:routed d st -> selected st=true -> exists b,word st (id value_d)=parts 12 b 4 621.
Proof.
 intros T S0. apply andb_true_iff in S0 as [D P].
 pose proof (PipelineFillOne.one _ _ H P) as Z0.
 destruct layout as (_&_&_&_&_&_&A&X&B&C&Y&E&W&F&G&I&J).
 destruct PipelineFillDispatch.pins as (_&_&_&_&_&_&O&_).
 change (flag st (id dispatch)=true) in D. rewrite bus,D.
 pose proof (tap_bit _ _ H _ _ _ O) as K. rewrite D in K.
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B)) as [N U].
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ E)) as [R V].
 pose proof (Select.mux_value _ _ H _ _ _ _ _ _ _ _ A ltac:(lia) N K U (T _ _ _ X)) as Q.
 pose proof (Select.mux_value _ _ H _ _ _ _ _ _ _ _ C ltac:(lia) R K V (T _ _ _ Y)) as Q0.
 rewrite (MatchFtqBus.same _ _ _ _ _ (conj N Q)).
 assert (B5:(pick st 1 (t chosen 6 5)=?1)=false) by (rewrite <-Reclaim.extract in Z0 by lia; exact Z0).
 assert (B4:(pick st 1 (t chosen 6 4)=?1)=true) by (rewrite <-Reclaim.extract in P by lia; exact P).
 assert (A5:Select.good d st 4 (RV.lit 4 13) 13) by (split;[lia|reflexivity]).
 assert (A4:Select.good d st 4 (RV.lit 4 12) 12) by (split;[lia|reflexivity]).
 pose proof (cat d st _ _ 4 621 _ _ ltac:(lia) ltac:(lia) A5 (Bus.good_tap _ _ H 621 _ ltac:(lia) I)) as C5.
 pose proof (cat d st _ _ 4 621 _ _ ltac:(lia) ltac:(lia) A4 (Bus.good_tap _ _ H 621 _ ltac:(lia) J)) as C4.
 rewrite (ExLoadResponse.conditional _ _ H _ 625 _ _ _ _ _ _ ltac:(lia) B (RobFlags.bit_at _ _ H _ G)
    C5 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))),B5,
   (MatchFtqBus.same _ _ _ _ _ (conj R Q0)),
   (ExLoadResponse.conditional _ _ H _ 625 _ _ _ _ _ _ ltac:(lia) E (RobFlags.bit_at _ _ H _ F)
    C4 (PhysicalPc.get _ _ H _ _ _ _ W)),B4.
 eexists;reflexivity.
Qed.
End Signals.
End PipelineFillPost.
