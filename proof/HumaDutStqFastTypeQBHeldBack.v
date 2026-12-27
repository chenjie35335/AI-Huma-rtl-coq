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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldDisjoint HumaDutPack.
Module StqFastTypeQBHeldBack.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

From Huma Require Import HumaStore.
Module Ops.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 17).
Lemma either a b l x y :
 drives l 17 (VExprBinOp VBinBOr (op a) (op b)) ->
 G (op a) x -> G (op b) y -> G (op l) (Z.lor x y).
Proof.
 intros T [X P] [Y Q].
 assert (B:0<=Z.lor x y<2^17) by exact
   (HumaStoreChecker.bitwise_bounded Z.lor orb x y 17 Z.lor_spec eq_refl ltac:(lia) X Y).
 split;[exact B|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact B|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
 change (Sret (HMapBits (szBOr (Build_SZ x 17 false) (Build_SZ y 17 false))) = value 17 (Z.lor x y)).
 unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma conditional l g n :
 atwidth g 1 -> drives l 17 (VExprCond (op g) (RV.lit 17 n) (RV.lit 17 0)) ->
 0<=n<2^17 -> G (op l) (if flag st (id g) then n else 0).
Proof.
 intros A M N. exact (LoadLogic.mux d st H _ _ _ _ _ _ _ _ n 0 M ltac:(lia)
  (tap_bit _ _ H _ _ _ A) (conj N eq_refl) ltac:(split;[lia|reflexivity])).
Qed.
Lemma blocked e f a h b c :
 atwidth e 1 -> atwidth f 1 ->
 drives a 1 (VExprUniOp VUniNot (op f)) -> drives h 1 (la (op e) (op a)) ->
 drives b 1 (VExprUniOp VUniNot (op e)) ->
 drives c 1 (VExprBinOp VBinLOr (op b) (op f)) ->
 flag st (id h)=true -> flag st (id c)=false.
Proof.
 intros E F A U B C N. pose proof (tap_bit _ _ H _ _ _ E) as X.
 pose proof (tap_bit _ _ H _ _ _ F) as Y.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ A Y) as Z.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ B X) as J.
 pose proof (logical _ _ H _ _ _ _ _ U X Z) as M.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ C J Y) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ M) in N. rewrite (ReadRoute.bit_value _ _ _ _ K).
 destruct (flag st (id e)),(flag st (id f));first [reflexivity|discriminate].
Qed.
Lemma gate x y m : G (op x) y ->
 drives m 17 (VExprCond (node 89879) (RV.lit 17 0) (op x)) ->
 G (op m) (if flag st 89879 then 0 else y).
Proof.
 intros X U. exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 0 y U ltac:(lia)
  (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity]) X).
Qed.
End Run.
End Ops.
End StqFastTypeQBHeldBack.
