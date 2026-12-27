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
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryRoute.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.

From Huma Require Import HumaDutPipelineFillAxiPins.
Import PipelineFillAxiPins.
From Huma Require Import HumaDutPipelineFillAxi.
Module PipelineFillLlc.
Definition ctx:=p 268626 871 1363.
Definition bypass:=p 268618 871 1355.
Definition done:=p 268619 871 1356.
Definition commit:=p 196252 107 86.
Definition bypass_done:=p 196425 111 589.
Definition complete:=p 196428 111 580.
Definition which:=p 196429 117 482.
Definition launch:=p 196427 117 457.
Definition wait_:=p 196395 107 66.
Definition empty:=p 196426 111 524.
Definition resp_do:=p 196430 120 216.
Definition next:=p 196453 123 498.
Definition ff:=p 324663 128 312.
Lemma pins:
 atwidth ctx 1 /\ atwidth bypass 1 /\ atwidth done 1 /\ atwidth commit 1 /\
 atwidth bypass_done 1 /\ atwidth wait_ 1 /\
 drives complete 1 (VExprBinOp VBinLOr (op done) (op commit)) /\
 drives which 1 (VExprCond (op bypass) (op bypass_done) (op complete)) /\
 drives empty 1 (inv wait_) /\ drives launch 1 (la (op ctx) (op empty)) /\
 drives resp_do 1 (la (op launch) (op which)) /\
 drives next 1 (VExprBinOp VBinLOr (op wait_) (op resp_do)) /\
 drives ff 1 (VExprCond (node 2) (op next) (RV.lit 1 0)) /\
 Capture.ff 1 (direct llc 1) (direct ff 1).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition silent st:=flag st 196395=false /\ flag st 196430=false /\
 (flag st 268626=true ->
  if flag st 268618 then flag st 196425=false else flag st 268619=false /\ flag st 196252=false).
Lemma quiet init env s j:DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true -> PipelineFillAxi.incoming (fst(s(S j)))=false ->
 silent (fst(s j)).
Proof.
 intros L P X.
 destruct pins as (C&B&D&M&Y&W&O&T&N&U&R&G&Z0&F).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [H V]].
 pose proof (Capture.capture _ _ _ H V _ _ _ F) as E.
 change (word (fst(s(S j))) 268644=word (fst(s j)) (id ff)) in E.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [A J]].
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ A J Z0 ltac:(lia) (PhysicalPc.get _ _ A _ _ _ _ (width_of _ _ _ G))),P in E.
 unfold PipelineFillAxi.incoming,flag in X. rewrite E in X.
 change (flag (fst(s j)) (id next)=false) in X.
 rewrite (ReadRoute.bit_value _ _ _ _ (PipelineRetryRoute.combine _ _ A _ _ _ _ _ G (tap_bit _ _ A _ _ _ W)
   (tap_bit _ _ A _ _ _ (width_of _ _ _ R)))) in X.
 apply orb_false_iff in X as [X K]. split;[exact X|]. split;[exact K|].
 intro S0. change (flag (fst(s j)) (id ctx)=true) in S0.
 pose proof (logical _ _ A _ _ _ _ _ U (tap_bit _ _ A _ _ _ C) (PipelineRetryCause.invert _ _ A _ _ _ N (tap_bit _ _ A _ _ _ W))) as H0.
 rewrite X,S0 in H0. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ A _ _ _ _ _ R H0
   (tap_bit _ _ A _ _ _ (width_of _ _ _ T)))) in K.
 change (flag (fst(s j)) (id which)=false) in K. unfold flag in K.
 rewrite (ExLoadResponse.conditional _ _ A _ 1 _ _ _ _ _ _ ltac:(lia) T (tap_bit _ _ A _ _ _ B)
  (PhysicalPc.get _ _ A _ _ _ _ Y) (PhysicalPc.get _ _ A _ _ _ _ (width_of _ _ _ O))) in K.
 change (flag (fst(s j)) 268618) with (flag (fst(s j)) (id bypass)).
 destruct (flag (fst(s j)) (id bypass));[exact K|].
 change (flag (fst(s j)) (id complete)=false) in K.
 rewrite (ReadRoute.bit_value _ _ _ _ (PipelineRetryRoute.combine _ _ A _ _ _ _ _ O
    (tap_bit _ _ A _ _ _ D) (tap_bit _ _ A _ _ _ M))) in K.
 exact (proj1 (orb_false_iff _ _) K).
Qed.
End PipelineFillLlc.
