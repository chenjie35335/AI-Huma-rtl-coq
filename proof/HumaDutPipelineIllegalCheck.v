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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.

From Huma Require Import HumaDutResultCheck HumaDutPtwNextDrobCheck HumaDutNpcDeepLdEval HumaDutWbRobLanes.
From Huma Require Import HumaDutPipelineLoadPfCheck HumaDutWbRobReflect.
Module PipelineIllegalCheck.
Import WbRob NpcDeepLdEval PipelineLoadPfCheck.
Definition operand src:=match src with
 |Start q=>op (e (flags q))
 |Next l=>tap_expr 1 (ReadZero.t l 7 0) end.
Definition data z:=if z=?0 then RV.lit 1 0 else tap_expr 1 (ReadZero.t (cell z) 193 153).
Definition probe:=(Z*Z*Z)%type.
Definition check f src s (p:probe):=
 let ' ((l,r),z):=p in
 drives_b f (cell l) 1 (VExprBinOp VBinBOr (operand src) (data z)) &&
 drives_b f (e (updated s)) 1 (VExprBinOp VBinBOr (op(cell l)) (op(cell r))) &&
 WbRobReflect.shape_b f (cell r) 1 && ((z=?0)||WbRobReflect.shape_b f (cell z) 193).
Fixpoint cert f src ss xs:=match ss,xs with
 |[],[]=>true
 |s::us,p::ps=> check f src s p && cert f (Next(out s)) us ps
 |_,_=>false end.
Definition key n:=SqNextEntries.start (n mod 8) (n/8)+13.
Definition test f n xs:=let r:=WbRobPending.entry n in let t:=WbRobEdge.entry n in
 (id (e(flags(init r)))=?key n) && cert f (Start(init r)) (stages r ++ map WbRobRest.port (suffix t)) xs.
Lemma restored ps n xs : test (cache ps) n xs = test (row_at cells) n xs.
Proof.
 unfold test; f_equal.
 generalize (Start(init (WbRobPending.entry n))) (stages (WbRobPending.entry n) ++ map WbRobRest.port (suffix (WbRobEdge.entry n))).
 intros src ss. revert src xs. induction ss as [|s ss IH];intros src [|[[l r] z] xs];try reflexivity.
 cbn [cert]. unfold check,drives_b,WbRobReflect.shape_b. now rewrite !cache_ok, IH.
Qed.
End PipelineIllegalCheck.
