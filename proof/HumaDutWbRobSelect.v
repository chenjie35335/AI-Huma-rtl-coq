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
From Huma Require Import HumaDutWbRob HumaDutWbRobTrace HumaDutWbRobLine HumaDutWbRobDecode
   HumaDutWbRobRows0 HumaDutWbRobRows1 HumaDutWbRobRows2 HumaDutWbRobRows3
   HumaDutWbRobRows4 HumaDutWbRobRows5.
Module WbRobSelect.
Import WbRob WbRobLine.
Definition paths w :=
  match id (packet w) with
  | 53237 => rows0 | 53232 => rows1 | 53226 => rows2
  | 53218 => rows3 | 53210 => rows4 | _ => rows5 end.
Definition selector w n := id (pulse (line (paths w) n)).
Lemma checked : Forall (fun w => WbRobLine.valid w (paths w)) winners.
Proof.
  constructor; [exact rows0_ok|]. constructor; [exact rows1_ok|].
  constructor; [exact rows2_ok|]. constructor; [exact rows3_ok|].
  constructor; [exact rows4_ok|]. constructor; [exact rows5_ok|]. constructor.
Qed.
Lemma exact_row d st w l r n :
  observed d st -> In (w,(l,r)) mapping -> 0<=n<128 ->
  flag st (selector w n) = (enabled st w && (rob_idx st w =? n)).
Proof.
  intros H M I. refine (WbRobDecode.decode d st H w l r (paths w) n M _ I).
  apply (proj1 (Forall_forall _ _) checked). exact (in_combine_l _ _ _ _ M).
Qed.
Theorem on_trace start env snapshots j w l r a :
  DutTrace.legal start env snapshots (S j) ->
  In (w,(l,r)) mapping ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  Arb.hit after a (fst l) = true ->
  regtag st w = a /\
  word after (id (Arb.payload (fst l))) = ArbInteger.result st r /\
  0 <= rob_idx st w < 128 /\
  flag st (selector w (rob_idx st w)) = true /\
  forall n, 0<=n<128 -> (flag st (selector w n) = true <-> rob_idx st w = n).
Proof.
  intros L M st after Hit.
  destruct (WbRobTrace.on_trace _ _ _ _ _ _ _ _ L M Hit) as [E [P [D I]]].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  fold st after in E,P,D,I. refine (conj P (conj D (conj I _))).
  split.
  - rewrite (exact_row d st _ _ _ _ H M I),E,Z.eqb_refl. reflexivity.
  - intros n N. rewrite (exact_row d st _ _ _ _ H M N),E. apply Z.eqb_eq.
Qed.
End WbRobSelect.
