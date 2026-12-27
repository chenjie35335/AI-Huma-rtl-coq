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
From Huma Require Import HumaDutWbRobMask HumaDutWbRobStep HumaDutWbRobRest.
Module WbRobKeep.
Import WbRobMask WbRobStep WbRobRest Select.
Local Notation net := (row_at cells).
Definition done st l := Z.testbit (pending st (Next l)) 0 = false.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma mask_value l m x :
  atwidth m 3 -> atwidth l 7 ->
  eqn_at net x 3 (VExprBinOp VBinBAnd (upper (Next l)) (op m)) ->
  good d st 3 (op x) (Z.land (pending st (Next l)) (word st (id m))).
Proof.
  intros T R D.
  destruct (previous _ _ H (Next l) R) as [[A E] _].
  destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [B J].
  assert (F : Z.land (pending st (Next l)) (word st (id m)) mod 2^3 =
              Z.land (pending st (Next l)) (word st (id m))).
  { rewrite <- Z.land_ones, <- Z.land_assoc, Z.land_ones by lia.
    now rewrite (Z.mod_small _ _ B). }
  assert (M : 0 <= Z.land (pending st (Next l)) (word st (id m)) < 2^3).
  { rewrite <- F. apply Z.mod_pos_bound;lia. }
  split; [exact M|]. apply (compute d st H _ _ _ _ _ _ D).
  apply Pack.resize_same; [lia|exact M|].
  unfold ev,op,node. cbn [evalExpr]. unfold ev in E. unfold rd in J. rewrite E,J.
  set (a:=pending st (Next l)). set (b:=word st (id m)).
  change (value 3 (Z.land ((a mod 2^3) mod 2^3) ((b mod 2^3) mod 2^3)) = value 3 (Z.land a b)).
  fold a in A. fold b in B. now rewrite !(Z.mod_small _ _ A),!(Z.mod_small _ _ B).
Qed.
Lemma advance l u :
  WbRobRest.path net l u -> atwidth l 7 -> done st l ->
  atwidth (out (port u)) 7 /\ done st (out (port u)).
Proof.
  intros (T & M & D & F & O) R Done.
  pose proof (width_of _ _ _ O) as U. split; [exact U|].
  destruct (joined _ _ H _ _ _ (mask_value _ _ _ M R D) F) as [y [Y K]].
  pose proof (tap_bit d st H _ _ _ T) as B.
  destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ O ltac:(lia) B Y
    (PhysicalPc.get _ _ H _ _ _ _ R)) as [_ V].
  change (rd d st (id (out (port u))) = value 7
    (if flag st (id (change_en u)) then y else word st (id l))) in V.
  rewrite (proj1 (typed d st H _ _ _ _ U)) in V.
  unfold done. cbn [pending]. unfold word at 1. rewrite V.
  destruct (flag st (id (change_en u)));[|exact Done].
  change (Z.testbit (bitSlice y 4 7) 0 = false). rewrite K,Z.land_spec.
  unfold done in Done. now rewrite Done.
Qed.
Lemma all_ports l us z :
  later net l us z -> atwidth l 7 -> done st l -> done st z.
Proof.
  revert l. induction us as [|u us IH];[intros l ->;auto|].
  intros l [P Q] R S. destruct (advance _ _ P R S) as [T U]. exact (IH _ Q T U).
Qed.
End Run.
End WbRobKeep.
