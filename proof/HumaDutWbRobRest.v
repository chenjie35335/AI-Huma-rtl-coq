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
From Huma Require Import HumaDutWbRobMask HumaDutWbRobStep HumaDutWbRobPending
 HumaDutRobDoneIndex HumaDutCapture.
Module WbRobRest.
Import WbRobMask.
Local Notation net := (row_at cells).
(* The remaining twelve write-back channels can only remove pending
   groups. A new allocation to the slot has priority over all of them. *)
Record event := Event { change_en:link; filter_bits:link; port:stage }.
Definition tapped l w := Tap (id l) w None (ReadZero.page l) (idx l).
Definition path f before u :=
  let s := port u in let m := filter_bits u in let g := change_en u in
  shape f g 1 /\ shape f m 3 /\
  eqn_at f (cleared s) 3 (VExprBinOp VBinBAnd (upper (Next before)) (op m)) /\
  four f (updated s) /\
  eqn_at f (out s) 7 (VExprCond (op g) (union (cleared s) (updated s)) (op before)).
Fixpoint later f before us z :=
  match us with [] => before = z
  | u::vs => path f before u /\ later f (out (port u)) vs z end.
Record tail := Tail {
  first:link; suffix:list event; last7:link; packed:ArbBus.bus; alloc:link; fresh:link;
  merged:link; gated:link; dest:link }.
Fixpoint valid f b :=
  match b with
  | ArbBus.Zero n => 0<n
  | ArbBus.Wire n x => 0<n /\ offset x = None /\ size x = n /\ shape f (L (key x) (Bus.page x) (Bus.index x)) n
  | ArbBus.Cat l r => valid f l /\ valid f r /\ 0 < ArbBus.width l /\ 0 < ArbBus.width r < 2^32
  end.
Definition slice t := ReadZero.t (gated t) 146 16.
Definition verified f n t :=
  WbRobPending.endpoint n = Next (first t) /\
  shape f (first t) 7 /\ later f (first t) (suffix t) (last7 t) /\
  valid f (packed t) /\ ArbBus.width (packed t) = 146 /\
  ArbBus.field (packed t) 12 7 = Some (Some (tapped (last7 t) 7)) /\
  shape f (alloc t) 1 /\ shape f (fresh t) 146 /\
  eqn_at f (merged t) 146 (VExprCond (op (alloc t)) (op (fresh t)) (ArbBus.expr (packed t))) /\
  eqn_at f (gated t) 146 (keep 146 (op (merged t))) /\
  id (dest t) = RobIndex.phy_idx n /\
  f (ReadZero.page (dest t)) (idx (dest t)) =
    Some (RV.Eqn (id (dest t)) 3 true None (RV.resize 3 (tap_expr 3 (slice t)))).
Fixpoint table f n ts :=
  match ts with [] => True | t::us => verified f n t /\ table f (S n) us end.
Lemma valid_restore ps b : valid (cache ps) b -> valid net b.
Proof.
  induction b as [n|n x|l A r B];cbn [valid]; auto.
  - unfold shape. rewrite cache_ok. auto.
  - intros (L & R & U). exact (conj (A L) (conj (B R) U)).
Qed.
Lemma available b : valid net b -> ArbBus.valid b.
Proof.
  induction b as [n|n x|l A r B];cbn [valid ArbBus.valid];auto.
  - intros (N & O & T & X). split;[exact N|]. unfold proper. rewrite O,T. exact (conj X eq_refl).
  - intros (L & R & U). exact (conj (A L) (conj (B R) U)).
Qed.
Lemma later_restore ps xs l z : later (cache ps) l xs z -> later net l xs z.
Proof.
  revert l. induction xs as [|x xs IH];[auto|]. intros l [P Q]. split;[|exact (IH _ Q)].
  unfold path,four,shape,eqn_at in *. repeat rewrite cache_ok in P. exact P.
Qed.
Lemma restore ps n ts : table (cache ps) n ts -> table net n ts.
Proof.
  revert n. induction ts as [|t us IH];[auto|]. intros n [T U]. split; [|exact (IH _ U)].
  destruct T as (A & B & L & V & R).
  refine (conj A (conj _ (conj (later_restore _ _ _ _ L) (conj (valid_restore _ _ V) _)))).
  - unfold shape in *. rewrite cache_ok in B. exact B.
  - unfold shape,eqn_at in *. repeat rewrite cache_ok in R. exact R.
Qed.
End WbRobRest.
