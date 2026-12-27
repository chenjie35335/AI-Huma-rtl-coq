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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdMmio HumaDutExLoadAgPins HumaDutLdOwnerPins
 HumaDutStq HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepLdEval.
Import ReadZero NpcBankCheck.
Definition cell (k:Z) := L (Z.shiftr k 24) (Z.to_nat (Z.land (Z.shiftr k 12) 4095)) (Z.to_nat (Z.land k 4095)).
Definition goto k w := tap_expr 1 (t k 64 w).
Definition wb:=(L 282486 504 695)
.
Definition mi:=L 129069 383 730.
Definition wiretest f l a b := drive f l 1 (la a b).
Definition test f l a c := drive f l 1 (VExprBinOp VBinEq (op a) (RV.lit 4 c)).
Definition mux4 f l c a b := drive f l 4 (VExprCond c a (op b)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Definition off (e:RV.expr):=ev d st e=value 1 0.
Definition same x l := good d st 4 (op l) x.
Lemma status l x: atwidth l 4 -> word st (id l)=x -> same x l.
Proof. intros W <-. exact (PhysicalPc.get d st H _ _ _ _ W). Qed.
Lemma flag_off l: atwidth l 1 -> flag st (id l)=false -> off (op l).
Proof. intros W A. pose proof (tap_bit _ _ H _ _ _ W) as G. rewrite A in G. exact G. Qed.
Lemma tap l q:atwidth l 64 -> 0<=q<64 -> Z.testbit (word st (id l)) q=false -> off (goto l q).
Proof.
 intros W Q A. rewrite <-Reclaim.extract in A by lia.
 destruct (good_tap _ _ H 1 (t l 64 q) ltac:(lia) ltac:(split;[exact W|cbn [t offset size];lia])) as [B T].
 change (0<=bitSlice (word st (id l)) q (q+1)<2) in B.
 change (ev d st (goto l q)=value 1 (bitSlice (word st (id l)) q (q+1))) in T.
 unfold off. rewrite T. apply Z.eqb_neq in A. f_equal;lia.
Qed.
Lemma low f l a c x : test (ResultCheck.cache f) l a c=true ->
 0<=x<2 -> 2<=c<16 -> same x a -> off (op l).
Proof.
 intros W X C T. unfold test in W. apply drive_ok in W.
 pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id l) (ReadZero.page l) (idx l)) 4 (op a) (RV.lit 4 c)
  x c W T ltac:(split;[lia|reflexivity])) as V.
 rewrite (proj2 (Z.eqb_neq x c) ltac:(lia)) in V. exact V.
Qed.
Lemma andl f l a b: wiretest (ResultCheck.cache f) l a (op b)=true ->
 widthb (ResultCheck.cache f) b 1=true -> off a -> off (op l).
Proof.
 intros W B A. unfold wiretest in W. apply drive_ok in W. apply width_ok in B.
 exact (logical _ _ H _ _ _ false _ W A (tap_bit _ _ H _ _ _ B)).
Qed.
Lemma andr f l a b: wiretest (ResultCheck.cache f) l (op a) b=true ->
 widthb (ResultCheck.cache f) a 1=true -> off b -> off (op l).
Proof.
 intros W B A. unfold wiretest in W. apply drive_ok in W. apply width_ok in B.
 pose proof (logical _ _ H _ _ _ _ false W (tap_bit _ _ H _ _ _ B) A) as X.
 rewrite andb_false_r in X. exact X.
Qed.
Lemma muxoff f l c a b x v : mux4 (ResultCheck.cache f) l c a b=true ->
 good d st 4 a v -> off c -> same x b -> same x l.
Proof.
 intros W [_ V] C [X E]. unfold mux4 in W. apply drive_ok in W. split;[exact X|].
 apply (compute _ _ H _ _ _ _ _ _ W). apply resize_same;[lia|exact X|].
 unfold off,ev in *. cbn [evalExpr]. rewrite C,V,E. reflexivity.
Qed.
Lemma literal f l c a b x : mux4 (ResultCheck.cache f) l c (RV.lit 4 a) b=true ->
 0<=a<16 -> off c -> same x b -> same x l.
Proof. intros W V. exact (muxoff _ _ _ _ _ _ a W (conj V eq_refl)). Qed.
Lemma branch f l c a b x : mux4 (ResultCheck.cache f) l c (op a) b=true ->
 widthb (ResultCheck.cache f) a 4=true -> off c -> same x b -> same x l.
Proof.
 intros W V. apply width_ok in V. exact (muxoff _ _ _ _ _ _ _ W (PhysicalPc.get _ _ H _ _ _ _ V)).
Qed.
Lemma filler f l c a b x : routed d st -> mux4 (ResultCheck.cache f) l c (op a) b=true ->
 inputb a=true -> off c -> same x b -> same x l.
Proof.
 intros R W I C [X E]. unfold mux4 in W. apply drive_ok in W. split;[exact X|].
 destruct (R _ _ _ (input_ok _ I)) as [v V].
 apply (compute _ _ H _ _ _ _ _ _ W). apply resize_same;[lia|exact X|].
 unfold off,ev,rd in *. cbn [evalExpr]. rewrite C,E. unfold op,node. cbn [evalExpr]. rewrite V. reflexivity.
Qed.
Lemma off_value l : off (op l) -> flag st (id l)=false.
Proof. intro A. exact (ReadRoute.bit_value d st (id l) false A). Qed.
Lemma same_value l x: atwidth l 4 -> same x l -> word st (id l)=x.
Proof. intros W X. exact (ExLoadMux.write d st H _ _ _ W (proj2 X)). Qed.
End Circuit.
End NpcDeepLdEval.
