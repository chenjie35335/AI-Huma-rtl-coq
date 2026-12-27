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
From Huma Require Import HumaDutWbRob.
Module WbRobLine.
Import WbRob.
Record path := Path { cmp : link; pulse : link }.
Definition expr w n :=
  let a := tap_expr 7 (slot w 101) in
  if n =? 0 then VExprUniOp VUniNot a else test a (RV.lit 7 n).
Definition wired_line w n p :=
  drives (cmp p) 1 (expr w n) /\
  drives (pulse p) 1 (la (op (completion w)) (op (cmp p))).
Fixpoint verifies w n (ls : list path) :=
  match ls with
  | [] => True
  | p::ps => wired_line w n p /\ verifies w (n+1) ps
  end.
Definition valid w ls := List.length ls = 128%nat /\ verifies w 0 ls.
Definition empty_path := Path (L 0 0 0) (L 0 0 0).
Definition line ls n := nth (Z.to_nat n) ls empty_path.
Lemma member w n ls i : verifies w n ls -> (i < List.length ls)%nat ->
  wired_line w (n + Z.of_nat i) (nth i ls empty_path).
Proof.
  revert i n. induction ls as [|p ps IH]; intros i n V I;
    cbn [List.length] in I;[lia|].
  destruct V as [T W]. destruct i.
  - rewrite Nat2Z.inj_0,Z.add_0_r. exact T.
  - rewrite Nat2Z.inj_succ. replace (n + Z.succ (Z.of_nat i)) with (n+1+Z.of_nat i) by lia.
    exact (IH i _ W ltac:(lia)).
Qed.
Lemma entry w n ls : valid w ls -> 0<=n<128 -> wired_line w n (line ls n).
Proof.
  intros [N T] I. pose proof (member _ _ _ (Z.to_nat n) T ltac:(lia)) as P.
  rewrite Z.add_0_l,Z2Nat.id in P by lia. exact P.
Qed.
End WbRobLine.
