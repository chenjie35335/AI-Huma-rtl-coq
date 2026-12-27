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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
From Huma Require Import HumaDutNpcNextPort HumaDutPrfEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextStage.
From Huma Require Import HumaDutNpcNextOther.
Module NpcNextCache.
Import ReadZero NpcNextOther.
Definition db := list (option (list RV.equation)).
Fixpoint cache (mask:list bool) (ps:list PrimString.string): db :=
  match mask,ps with
  | k::ks,p::pt => (if k then RV.decode p else None)::cache ks pt
  | _,_ => []
  end.
Definition slot (c:db) p i :=
  match nth_error c p with Some (Some es) => nth_error es i | _=> None end.
Definition coherent (c:db) ps := forall p i e, slot c p i = Some e -> row_at ps p i = Some e.
Lemma cache_ok m ps : coherent (cache m ps) ps.
Proof.
  unfold coherent, slot, row_at. revert ps.
  induction m as [|b bs IH]; intros [|a ps] [|p] i e; cbn [cache nth_error]; try discriminate.
  - destruct b;[auto|discriminate].
  - apply IH.
Qed.
Definition lookup c l := slot c (ReadZero.page l) (idx l).
Definition widthb c l w :=
  match lookup c l with
  | Some (RV.Eqn k u _ None _) => (k =? id l) && (u =? w)
  | _ => false end.
Lemma width_ok c (C:coherent c cells) l w : widthb c l w = true -> atwidth l w.
Proof.
  unfold widthb, atwidth, located. destruct (lookup c l) as [[k u f [a|] x]|] eqn:E; try discriminate.
  rewrite (C _ _ _ E), andb_true_iff, !Z.eqb_eq. auto.
Qed.
Definition inputb c l :=
  match lookup c l with
  | Some (RV.Eqn k _ _ None _) => k =? id l
  | _ => false end.
Lemma input_ok c (C:coherent c inputs) l : inputb c l = true -> input_at (id l) (ReadZero.page l) (idx l).
Proof.
  unfold inputb, input_at. destruct (lookup c l) as [[k u f [a|] x]|] eqn:E; try discriminate.
  rewrite (C _ _ _ E), Z.eqb_eq. auto.
Qed.
Definition driveb c l x y z :=
  match lookup c l with
  | Some (RV.Eqn k w false None
      (VExprBinOp VBinBAnd
        (VExprCast (VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some wa) va))))
          (VExprCond (VExprId a) (VExprId b) (VExprId d)))
        (VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some wb) vb)))))) =>
    (k =? id l) && (w =? 32) && (wa =? 32) && (va =? 32) && (wb =? 32) &&
    (vb =? 4294967295) && (a =? id x) && (b =? id y) && (d =? id z)
  | _=> false end.
Lemma drive_ok c (C:coherent c cells) l x y z :
  driveb c l x y z = true -> drives l 32 (VExprCond (op x) (op y) (op z)).
Proof.
  unfold driveb, drives. destruct (lookup c l) as [[k u [] [a|] e]|] eqn:E; try discriminate.
  rewrite (C _ _ _ E). intros H.
  repeat match type of H with context[match ?a with _ => _ end] => destruct a; try discriminate end.
  repeat rewrite andb_true_iff in H. repeat rewrite Z.eqb_eq in H.
  repeat match goal with J : _ /\ _ |- _ => destruct J end.
  subst. reflexivity.
Qed.
Definition certb c a prev s :=
  widthb c (pulse s) 1 && widthb c (payload s) 32 &&
  driveb c (out s) (pulse s) (payload s) prev &&
  match ctrl s with
  | None => true
  | Some g =>
    widthb c (enable g) 1 && widthb c (data g) 32 &&
    driveb c (choice g) (enable g) (data g) prev &&
    driveb c (payload s) (pulse s) (choice g) (fill g) &&
    inputb a (fill g)
  end.
Fixpoint validb c a start xs :=
  match xs with [] => true | s::ss => certb c a start s && validb c a (out s) ss end.
Definition linkb x y :=
  (id x =? id y) && Nat.eqb (ReadZero.page x) (ReadZero.page y) && Nat.eqb (idx x) (idx y).
Lemma link_ok x y : linkb x y = true -> x = y.
Proof.
  destruct x, y. unfold linkb. cbn [id ReadZero.page idx].
  rewrite !andb_true_iff, Z.eqb_eq, !Nat.eqb_eq. intros [[-> ->] ->]. reflexivity.
Qed.
Definition rowb c a n r :=
  (id (base r) =? RobIndex.phy_idx n - 14) && widthb c (base r) 32 &&
  validb c a (base r) (nodes r) && linkb (endpoint (base r) (nodes r)) (result r) &&
  widthb c (result r) 32.
Fixpoint tableb c a ns rs :=
  match ns,rs with
  | [],[] => true
  | n::nt,r::rt => rowb c a n r && tableb c a nt rt
  | _,_ => false end.
Section Sound.
Variables c a : db.
Hypotheses (C : coherent c cells) (A : coherent a inputs).
Lemma cert_ok prev s : certb c a prev s = true -> certified prev s.
Proof.
  unfold certb, certified. destruct (ctrl s); rewrite !andb_true_iff;
  intros H; repeat match goal with J : _ /\ _ |- _ => destruct J end;
  repeat split; eauto using width_ok, drive_ok, input_ok.
Qed.
Lemma valid_ok prev xs : validb c a prev xs = true -> valid prev xs.
Proof.
  revert prev. induction xs; intros; cbn [validb valid] in *; [trivial|].
  apply andb_true_iff in H as [E F]. split; [apply cert_ok|apply IHxs];assumption.
Qed.
Lemma row_ok n r : rowb c a n r = true -> verified n r.
Proof.
  unfold rowb, verified. rewrite !andb_true_iff, Z.eqb_eq.
  intros [[[[E B] V] L] W]. repeat split; eauto using width_ok,valid_ok,link_ok.
Qed.
Lemma table_ok ns rs : tableb c a ns rs = true -> Forall2 verified ns rs.
Proof.
  revert rs. induction ns as [|n ns IH]; intros [|r rs]; cbn [tableb]; try discriminate.
  - constructor.
  - rewrite andb_true_iff. intros [E F]. constructor; [apply row_ok|apply IH];assumption.
Qed.
End Sound.
Lemma sound ms ma ns rs :
  tableb (cache ms cells) (cache ma inputs) ns rs = true -> Forall2 verified ns rs.
Proof. apply table_ok; apply cache_ok. Qed.
End NpcNextCache.
