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

Module PipelineWriteParkLogic.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma choices l a b c x y:drives l 4 (VExprCond (op a) b c) ->
 atwidth a 1 -> Select.good d st 4 b x -> Select.good d st 4 c y ->
 x<>9 -> y<>9 -> word st (id l)<>9.
Proof.
 intros D A B C X Y. rewrite (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ _ _ ltac:(lia) D (tap_bit _ _ H _ _ _ A) B C).
 destruct (flag _ _);assumption.
Qed.
Lemma sliced l a q b c x y:0<=q<64 -> drives l 4 (VExprCond (goto a q) b c) ->
 atwidth a 64 -> Select.good d st 4 b x -> Select.good d st 4 c y ->
 x<>9 -> y<>9 -> word st (id l)<>9.
Proof.
 intros Q D A B C X Y.
 destruct (good_tap _ _ H 1 (t a 64 q) ltac:(lia) ltac:(split;[exact A|cbn [t offset size];lia])) as [W T].
 destruct (ReadZero.bool1 _ W) as [v E]. rewrite E in T.
 rewrite (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ _ _ ltac:(lia) D T B C). destruct v;assumption.
Qed.
Lemma fallback l a b c:drives l 4 (VExprCond (op a) (op b) (op c)) ->
 atwidth a 1 -> atwidth b 4 -> atwidth c 4 ->
 word st (id b)<>9 -> word st (id c)<>9 -> word st (id l)<>9.
Proof.
 intros D A B C. exact (choices _ _ _ _ _ _ D A
   (PhysicalPc.get _ _ H _ _ _ _ B) (PhysicalPc.get _ _ H _ _ _ _ C)).
Qed.
Lemma option_ l a b x:drives l 4 (VExprCond (op a) (RV.lit 4 x) (op b)) ->
 atwidth a 1 -> atwidth b 4 -> 0<=x<16 -> x<>9 -> word st (id b)<>9 -> word st (id l)<>9.
Proof.
 intros D A B W X. exact (choices _ _ _ _ x _ D A (conj W eq_refl) (PhysicalPc.get _ _ H _ _ _ _ B) X).
Qed.
Lemma forced l a b u:routed d st -> drives l 4 (VExprCond (op a) (op b) (op u)) ->
 atwidth a 1 -> atwidth b 4 -> inputb u=true -> flag st (id a)=true ->
 word st (id l)=word st (id b).
Proof.
 intros U D A B I V. pose proof (tap_bit _ _ H _ _ _ A) as P. rewrite V in P.
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [W Y].
 exact (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)
   (Select.mux_value _ _ H _ _ _ _ _ _ _ _ D ltac:(lia) W P Y (U _ _ _ (input_ok _ I)))).
Qed.
Lemma pmux l a b u x y z:routed d st -> drives l 4 (choice a b u x y z) ->
 atwidth a 1 -> atwidth b 1 -> inputb u=true -> atwidth x 4 -> atwidth y 4 -> atwidth z 4 ->
 flag st (id a)=true -> flag st (id b)=false -> word st (id l)=word st (id x).
Proof.
 intros U D A B I X Y Z V W.
 pose proof (tap_bit _ _ H _ _ _ A) as F. rewrite V in F.
 pose proof (tap_bit _ _ H _ _ _ B) as G. rewrite W in G.
 destruct (PhysicalPc.get _ _ H _ _ _ _ X) as [R S0].
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ Y)) as S1.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ Z)) as S2.
 destruct (U _ _ _ (input_ok _ I)) as [v T].
 apply (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|exact R|].
 unfold choice,join,ev,RV.cast,op,node. cbn [evalExpr]. unfold rd in F,G,S0,S1,S2,T.
 rewrite F,G,S0,S1,S2,T. reflexivity.
Qed.
End Logic.
End PipelineWriteParkLogic.
