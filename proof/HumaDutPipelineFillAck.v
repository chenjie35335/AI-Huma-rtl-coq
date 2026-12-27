From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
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

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutCapture HumaDutExLoadBits HumaDutMatchDecodeBus.

From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillSend.
Import PipelineFillSend.
From Huma Require Import HumaDutPipelineFillAckPins.
Import PipelineFillAckPins.
Module PipelineFillAck.
Definition usable st:=request st && negb (flag st 194413).
Definition prepared st:=flag st 268545.
Section View.
Variables d st:State.
Hypothesis H:observed d st.
Lemma lowest:PhysicalGuard.read d st (id dc) (usable st).
Proof.
 destruct arbiter as (A&_&_&F&G&_). destruct PipelineFillSend.pins as (_&_&_&_&_&_&_&_&D).
 exact (logical _ _ H _ _ _ _ _ G (tap_bit _ _ H _ _ _ (width_of _ _ _ D))
   (PipelineRetryCause.invert _ _ H _ _ _ F (tap_bit _ _ H _ _ _ A))).
Qed.
Lemma pick_dc:(pick st 1 (t first 2 0)=?1)=usable st.
Proof.
 destruct arbiter as (_&Y&_&_&_&A&B&C&_).
 pose proof (tap_bit _ _ H _ _ _ Y) as F.
 pose proof (lowest) as G.
 pose proof (join_value d st 1 1 (op periph) (op dc) _ _ ltac:(lia) ltac:(lia) F G) as J.
 change (ev d st pair=value 2 (parts (Z.b2z (flag st (id periph))) (Z.b2z (usable st)) 1 1)) in J.
 set (x:=flag st (id periph)) in *. set (y:=usable st) in *.
 assert (P:rd d st (id invert)=value 2 (parts (Z.b2z (negb x)) (Z.b2z (negb y)) 1 1)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   unfold ev,RV.resize,RV.cast,ExLoadBits.invert. cbn [evalExpr]. unfold ev in J. rewrite J.
   destruct x,y;reflexivity. }
 assert (Q:rd d st (id inc)=value 2 ((parts (Z.b2z (negb x)) (Z.b2z (negb y)) 1 1+1) mod 4)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ B).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in P. rewrite P.
   destruct x,y;reflexivity. }
 assert (R:word st (id first)=Z.land (parts (Z.b2z x) (Z.b2z y) 1 1)
     ((parts (Z.b2z (negb x)) (Z.b2z (negb y)) 1 1+1) mod 4)).
 { apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ C)). apply (Frame.compute _ _ H _ _ _ _ _ _ C).
   unfold ev,RV.resize,RV.cast,ExLoadBits.both. cbn [evalExpr]. unfold ev in J. rewrite J.
   unfold op,node. cbn [evalExpr sfbits]. unfold rd in Q. rewrite Q.
   destruct x,y;reflexivity. }
 change ((bitSlice (word st (id first)) 0 1=?1)=y). rewrite R. destruct x,y;reflexivity.
Qed.
End View.
Lemma accepted init env s j:DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true ->
 let st:=fst(s j) in let aft:=fst(s(S j)) in
 ack aft=usable st && prepared st /\ prepared aft=usable st && negb (prepared st).
Proof.
 intros L P. cbv zeta. destruct registers as (O&D&T&A&G&M&V&W).
 destruct arbiter as (_&_&B&_&_&_&_&_&X).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [R U]].
 pose proof (Capture.capture _ _ _ R U _ _ _ V) as Y.
 pose proof (Capture.capture _ _ _ R U _ _ _ W) as Z0.
 change (word (fst(s(S j))) 268500=pick (fst(s j)) 1 (t save 2 1)) in Y.
 change (word (fst(s(S j))) 268545=word (fst(s j)) (id latch)) in Z0.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H K]].
 pose proof (RobFlags.bit_at _ _ H _ X) as J. rewrite (pick_dc _ _ H) in J.
 pose proof (logical _ _ H _ _ _ _ _ T J (tap_bit _ _ H _ _ _ B)) as T0.
 pose proof (logical _ _ H _ _ _ _ _ A J (PipelineRetryCause.invert _ _ H _ _ _ D (tap_bit _ _ H _ _ _ B))) as A0.
 pose proof (join_value d (fst(s j)) 1 1 (op pass) (op other) _ _ ltac:(lia) ltac:(lia) T0 (tap_bit _ _ H _ _ _ O)) as E.
 pose proof (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H K G ltac:(lia)
   (conj (ArbBus.range _ _ 1 1 ltac:(lia) ltac:(lia)) E)) as E0.
 rewrite P in E0.
 unfold ack,prepared. unfold flag at 1. rewrite Y.
 split.
 - change ((bitSlice (word (fst(s j)) (id save)) 1 2=?1)=usable (fst(s j)) && flag (fst(s j)) (id ready)).
   rewrite E0. destruct (usable (fst(s j))), (flag (fst(s j)) (id ready)), (flag (fst(s j)) (id other));reflexivity.
 - rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H K M ltac:(lia)
     (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A))),P in Z0.
   unfold flag at 1. rewrite Z0. exact (ReadRoute.bit_value _ _ _ _ A0).
Qed.
End PipelineFillAck.
