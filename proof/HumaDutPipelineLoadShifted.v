From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
Module PipelineLoadShifted.
Import PipelineLoadExtend NpcBankCheck.
Record group := Row { meta:link; width:Z; off:Z; arg:link; byte:link; half:link; ub:link; uh:link; unk:link; result:link }.
Definition low p:=t (meta p) (width p) (off p).
Definition high p:=t (meta p) (width p) (off p+2).
Definition path p :=
 proper 2 (low p) /\ proper 1 (high p) /\ atwidth (arg p) 32 /\
 drives (byte p) 1 (VExprUniOp VUniNot (tap_expr 2 (low p))) /\
 drives (half p) 1 (VExprBinOp VBinEq (tap_expr 2 (low p)) (RV.lit 2 1)) /\
 drives (ub p) 32 (ext true (tap_expr 1 (high p)) (arg p)) /\
 drives (uh p) 32 (ext false (tap_expr 1 (high p)) (arg p)) /\
 inputb (unk p)=true /\
 drives (result p) 32 (PipelineWriteParkPins.choice (byte p) (half p) (unk p) (ub p) (uh p) (arg p)).
Section Test.
Variables d st : State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Lemma choose l a b u x y z v:
 drives l 32 (PipelineWriteParkPins.choice a b u x y z) ->
 atwidth a 1 -> atwidth b 1 -> inputb u=true -> atwidth x 32 -> atwidth y 32 -> atwidth z 32 ->
 PhysicalGuard.read d st (id a) (v=?0) -> PhysicalGuard.read d st (id b) (v=?1) ->
 word st (id l)=(if v=?0 then word st (id x) else if v=?1 then word st (id y) else word st (id z)).
Proof.
 intros D A B I X Y Z F G.
 destruct (PhysicalPc.get _ _ H _ _ _ _ X) as [R S0].
 destruct (PhysicalPc.get _ _ H _ _ _ _ Y) as [R1 S1].
 destruct (PhysicalPc.get _ _ H _ _ _ _ Z) as [R2 S2].
 destruct (U _ _ _ (input_ok _ I)) as [w T].
 apply (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|destruct (_=?_);[exact R|destruct (_=?_);assumption]|].
 unfold PipelineWriteParkPins.choice,join,ev,RV.cast,op,node. cbn [evalExpr]. unfold rd in F,G,S0,S1,S2,T.
 rewrite F,G,S0,S1,S2,T. destruct (v=?0) eqn:P,(v=?1) eqn:Q;try reflexivity.
 apply Z.eqb_eq in P,Q;lia.
Qed.
Definition evaluate v (u:bool) x:=if v=?0 then cast true u x else if v=?1 then cast false u x else x.
Lemma issued p:path p -> word st (id (result p))=
 evaluate (pick st 2 (low p)) (pick st 1 (high p)=?1) (word st (id (arg p))).
Proof.
 intros (L&M&A&B&C&J&K&I&D).
 destruct (good_tap _ _ H 2 _ ltac:(lia) L) as [N E].
 set (v:=pick st 2 (low p)) in *. change (0<=v<4) in N.
 assert (Cases:v=0 \/ v=1 \/ v=2 \/ v=3) by lia.
 assert (X:PhysicalGuard.read d st (id (byte p)) (v=?0)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,RV.resize,RV.cast in *.
   cbn [evalExpr sfbits]. rewrite E. destruct Cases as [->|[->|[->| ->]]];reflexivity. }
 assert (Y:PhysicalGuard.read d st (id (half p)) (v=?1)).
 { apply (compute _ _ H _ _ _ _ _ _ C). unfold ev,RV.resize,RV.cast in *.
   cbn [evalExpr sfbits]. rewrite E. destruct Cases as [->|[->|[->| ->]]];reflexivity. }
 pose proof (RobFlags.bit_at d st H _ M) as W.
 rewrite (choose _ _ _ _ _ _ _ _ D (width_of _ _ _ B) (width_of _ _ _ C) I
   (width_of _ _ _ J) (width_of _ _ _ K) A X Y).
 rewrite (route _ _ true _ _ _ _ H A J W),(route _ _ false _ _ _ _ H A K W).
 reflexivity.
Qed.
End Test.
End PipelineLoadShifted.
