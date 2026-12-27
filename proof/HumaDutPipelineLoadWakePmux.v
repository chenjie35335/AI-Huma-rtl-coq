From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.

From Huma Require Import HumaDutExLoadResponse HumaDutExLoadMux HumaDutSelect HumaDutPack.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
From Huma Require Import HumaNative HumaDutPipelineWriteParkPins HumaDutStore HumaDutPc.
Import Select NativeStore NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.


From Huma Require Import HumaDutGuard HumaDutResultCheck HumaDutPipelineLoadWakeSetPins HumaDutNpcDeepLdIqLsuDataPins.
Module PipelineLoadWakePmux.
Import PipelineLoadWakeSetPins.
Lemma choose d st (H:observed d st) (U:routed d st) l a b u x y w v z i j :
 0<w -> drives l w (pm a b u x y w) -> fast u=true ->
 PhysicalGuard.read d st (id a) i -> PhysicalGuard.read d st (id b) j ->
 Select.good d st w x v -> Select.good d st w y z -> (i=true -> j=false) ->
 word st (id l)=if i then v else if j then z else 0.
Proof.
 intros W D I A B [X S0] [Y S1] N.
 unfold fast in I. rewrite NpcDeepLdIqLsuDataPins.byinput_ok in I.
 destruct (U _ _ _ (input_ok _ I)) as [c T].
 apply (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[exact W|destruct i,j;first [assumption|split;[lia|apply Z.pow_pos_nonneg;lia]]|].
 unfold pm,join,ev,RV.cast,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in A,B. unfold rd in T. unfold ev in S0,S1.
 rewrite A,B,S0,S1,T. destruct i,j;[discriminate (N eq_refl)|reflexivity..].
Qed.
End PipelineLoadWakePmux.
