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

Module StqFastTypePfCert.
Definition operand src := match src with
 | Start q => op (a (flags q))
 | Next l => tap_expr 1 (ReadZero.t l 7 3) end.
Definition upd src := VExprBinOp VBinBOr (operand src) (RV.lit 1 0).
Fixpoint cert (f:lookup_fn) src ss := match ss with
 | [] => true
 | u::us => GprPermitFast.drives_b f (a (updated u)) 1 (upd src) && cert f (Next (out u)) us end.
Lemma restore ps src ss : cert (cache ps) src ss = cert (row_at cells) src ss.
Proof.
 revert src;induction ss;intro src;[reflexivity|].
 cbn [cert]. unfold GprPermitFast.drives_b at 1. rewrite cache_ok,IHss. reflexivity.
Qed.
Definition key n := SqNextEntries.start (n mod 8) (n/8) + 20.
Definition test f n :=
 let r:= WbRobPending.entry n in let t:=WbRobEdge.entry n in
 (id (a (flags (init r))) =? key n) &&
 cert f (Start (init r)) (stages r ++ map WbRobRest.port (suffix t)).
Definition pages := [8;9;10;390;391;410;411;426;427;442;443;454;455;466;467;522;532;533;563;564;575;576;619;620;641;642;649;650;754;766;767;777;778;780;781]%nat.
Lemma checked : forallb (test (cache pages)) (seq 0 128)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma physical n : (n<128)%nat ->
 let r:= WbRobPending.entry n in let t:=WbRobEdge.entry n in
 id (a (flags (init r))) = key n /\
 cert (row_at cells) (Start (init r)) (stages r ++ map WbRobRest.port (suffix t))=true.
Proof.
 intros N. pose proof (proj1 (forallb_forall _ _) checked n (proj2 (in_seq 128 0 n) ltac:(lia))) as C.
 unfold test in C. rewrite restore,andb_true_iff,Z.eqb_eq in C. exact C.
Qed.
End StqFastTypePfCert.
