From Coq Require Import btauto.Btauto.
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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcMath HumaDutPipelineLoadHeldMmLlcPins.
Import PipelineLoadHeldMmLlcMath PipelineLoadHeldMmLlcPins.
Module PipelineLoadHeldMmLlcStage.
Definition entries st i:=word st (268608+Z.of_nat i).
Definition safe st:=forall i, (i<9)%nat -> Z.of_nat i<count st -> entries st i=0.
Definition sources st:=
 (flag st 195890=true -> word st 268685=0) /\
 (flag st 195888=true -> word st 197696=0) /\
 (flag st 195886=true -> word st 197711=0).
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Local Notation G:=(good d st 4).
Lemma compare i t p v: 0<=i<9 ->
 drives t 1 (if i=?0 then VExprUniOp VUniNot (node p) else VExprBinOp VBinEq (node p) (RV.lit 4 i)) ->
 G (node p) v -> B (id t) (v=?i).
Proof.
 intros I T X. destruct (i=?0) eqn:E.
 - apply Z.eqb_eq in E. subst i. destruct X as [V X].
   apply (compute _ _ H _ _ _ _ _ _ T).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev,node in X. cbn [evalExpr] in X. rewrite X. cases4 v.
 - exact (PtwHit.equal _ _ H _ _ _ 4 _ _ _ i T X ltac:(split;[lia|reflexivity])).
Qed.
Definition result (i:Z) old pos en dat :=
 exists e v,B en e /\ G (node dat) v /\ (i<pos -> (if e then v else old)=0).
Lemma insert i old pos t p acc src f g h w r:
 0<=i<9 -> check i t p acc src (node f) g ->
 G (node p) pos -> B acc r -> G (node src) (word st src) ->
 (r=true -> word st src=0) ->
 B f h -> G g w -> (i<pos -> (if h then w else old)=0) ->
 result i old (plus pos r) (id (enable t)) (id (data t)).
Proof.
 intros I (A&D&E&F) P R X Z L W Y.
 pose proof (compare _ _ _ _ I A P) as C.
 pose proof (PtwNext.land _ _ H _ _ _ _ _ _ _ D R C) as S.
 pose proof (ReadTree.select_bit _ _ H _ _ _ _ _ _ _ true _ E S
   ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ L)) as M.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ F ltac:(lia) S X W) as Q.
 refine (ex_intro _ _ (ex_intro _ _ (conj M (conj Q _)))).
 intros K. unfold plus in K. destruct r eqn:T.
 - destruct (Z.eqb_spec pos i);cbn [andb];[exact (Z eq_refl)|].
   apply Y. change (i<(pos+1) mod 16) in K. destruct P as [U _]. change (0<=pos<16) in U. pose proof (Z.div_mod (pos+1) 16 ltac:(lia)). pose proof (Z.div_pos (pos+1) 16 ltac:(lia) ltac:(lia)). rewrite ?Z.add_0_r,?Z.mod_small in K by lia;lia.
 - cbn [andb]. apply Y. change (i<(pos+0) mod 16) in K. destruct P as [U _]. change (0<=pos<16) in U. pose proof (Z.div_mod (pos+1) 16 ltac:(lia)). pose proof (Z.div_pos (pos+1) 16 ltac:(lia) ltac:(lia)). rewrite ?Z.add_0_r,?Z.mod_small in K by lia;lia.
Qed.
End Logic.
End PipelineLoadHeldMmLlcStage.

