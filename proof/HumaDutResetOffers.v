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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore
  HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneBase HumaDutRobDoneOccupancy
  HumaDutRobDoneCapacity HumaDutRobDoneRoom HumaDutRobDoneTally HumaDutResetEmpty
  HumaDutResetDispatch HumaDutResetRename HumaDutRobDoneLaunch.
From Huma Require Import HumaDutReadZero HumaDutExLoadAgCheck HumaDutNpcNextCache HumaDutStq.
Module ResetOffers.
Import Bus Frame NativeStore LoadLogic ResetEmpty ResetDispatch ResetRename.
(* Both paths start from the same pair of cleared 8-bit registers.
   Check every individual driver against the decoded DUT before using it. *)
Record lane := Lane {
  bitpos:Z; lp:ReadZero.link; left_out:ReadZero.link;
  rp:ReadZero.link; right_out:ReadZero.link;
  mux:Z; mux_row:nat; gate:Z; gate_row:nat; final:ReadZero.link
}.
Definition rows := [
  Lane 7 (ReadZero.L 177156 523 204) (ReadZero.L 177157 524 364)
    (ReadZero.L 7213 457 132) (ReadZero.L 7215 460 68)
    7228 285 7229 200 (ReadZero.L 273591 532 6);
  Lane 6 (ReadZero.L 177153 523 203) (ReadZero.L 177154 524 363)
    (ReadZero.L 7196 457 106) (ReadZero.L 7197 460 8)
    7210 283 7211 197 (ReadZero.L 273593 531 814);
  Lane 5 (ReadZero.L 177119 523 202) (ReadZero.L 177127 524 362)
    (ReadZero.L 7179 457 80) (ReadZero.L 7180 459 235)
    7193 281 7194 194 (ReadZero.L 273595 531 780);
  Lane 4 (ReadZero.L 177089 523 201) (ReadZero.L 177095 524 361)
    (ReadZero.L 7162 457 54) (ReadZero.L 7163 459 175)
    7176 279 7177 191 (ReadZero.L 273597 531 746);
  Lane 3 (ReadZero.L 177058 523 200) (ReadZero.L 177063 524 360)
    (ReadZero.L 7145 457 28) (ReadZero.L 7146 459 115)
    7159 277 7160 188 (ReadZero.L 273600 531 712);
  Lane 2 (ReadZero.L 177018 523 199) (ReadZero.L 177027 524 359)
    (ReadZero.L 7128 457 2) (ReadZero.L 7129 459 54)
    7142 275 7143 185 (ReadZero.L 273602 531 678);
  Lane 1 (ReadZero.L 176974 523 198) (ReadZero.L 176983 524 358)
    (ReadZero.L 7111 455 271) (ReadZero.L 7112 456 873)
    7124 273 7126 182 (ReadZero.L 273604 531 644);
  Lane 0 (ReadZero.L 176939 523 197) (ReadZero.L 176946 524 357)
    (ReadZero.L 7092 440 587) (ReadZero.L 7093 444 13)
    7107 271 7108 179 (ReadZero.L 273606 531 610)].
Definition mask :=
  List.repeat false 440 ++
  List.repeat true 1 ++
  List.repeat false 3 ++
  List.repeat true 1 ++
  List.repeat false 10 ++
  List.repeat true 3 ++
  List.repeat false 1 ++
  List.repeat true 2 ++
  List.repeat false 62 ++
  List.repeat true 3 ++
  List.repeat false 1 ++
  List.repeat true 1 ++
  List.repeat false 3 ++
  List.repeat true 2.
Definition check_wire c l e :=
  ExLoadAgCheck.lineb (NpcNextCache.slot c)
    (Stq.Pin (ReadZero.id l) (ReadZero.page l) (ReadZero.idx l)) 1 false e.
Lemma wire_ok c (C:NpcNextCache.coherent c cells) l e :
  check_wire c l e=true ->
  row_at cells (ReadZero.page l) (ReadZero.idx l)=Some (eqn (ReadZero.id l) e).
Proof. intro X. exact (C _ _ _ (ExLoadAgCheck.line_ok _ _ _ _ _ X)). Qed.
Definition verify c l :=
  (0<=?bitpos l) && (bitpos l<?8) &&
  NpcNextCache.widthb c (lp l) 1 && NpcNextCache.widthb c (rp l) 1 &&
  check_wire c (left_out l) (VExprBinOp VBinBAnd (sel 256533 (bitpos l)) (ReadZero.op (lp l))) &&
  check_wire c (right_out l) (VExprBinOp VBinLAnd (sel 235779 (bitpos l)) (ReadZero.op (rp l))) &&
  check_wire c (ReadZero.L (mux l) 525 (mux_row l))
    (VExprCond (node 223849) (ReadZero.op (left_out l)) (ReadZero.op (right_out l))) &&
  check_wire c (ReadZero.L (gate l) 527 (gate_row l))
    (VExprBinOp VBinLAnd (node 7227) (node (mux l))) &&
  check_wire c (final l) (VExprCond (node 2) (node (gate l)) (RV.lit 1 0)).
Lemma checked : forallb (verify (NpcNextCache.cache mask cells)) rows=true.
Proof. vm_compute;reflexivity. Qed.
Section Lanes.
Variables d f st : State.
Variable b : bool.
Hypotheses (H:observed d st) (G:observed f st) (T:PhysicalGuard.read f st 2 b)
  (V:located 863 451 256533 8) (W:located 848 1138 235779 8)
  (N:word st 256533=0) (D:word st 235779=0).
Lemma clear_lane c (C:NpcNextCache.coherent c cells) l :
  verify c l=true -> rd d st (ReadZero.id (final l))=value 1 0.
Proof.
  unfold verify. rewrite !andb_true_iff, Z.leb_le,Z.ltb_lt.
  intros [[[[[[[[I J] L] R] A] B] X] Y] Z].
  pose proof (low_gate f st G _ _ _ (bitpos l) _ _ _ _ _ true V N (conj I J)
    (NpcNextCache.width_ok _ C _ _ L) _ (wire_ok _ C _ _ A)) as P.
  pose proof (low_gate f st G _ _ _ (bitpos l) _ _ _ _ _ false W D (conj I J)
    (NpcNextCache.width_ok _ C _ _ R) _ (wire_ok _ C _ _ B)) as Q.
  pose proof (wire_ok _ C _ _ Z) as E.
  pose proof (propagate f st G _ _ (mux l) (gate l) _ (mux_row l) (gate_row l) _ _
    b P Q (wire_ok _ C _ _ X) (wire_ok _ C _ _ Y) E T) as U.
  rewrite (read_eq _ _ _ (proj1 (Frame.lookup d st H _ _ _ E))).
  rewrite <- (read_eq _ _ _ (proj1 (Frame.lookup f st G _ _ _ E))). exact U.
Qed.
Lemma clear_all c (C:NpcNextCache.coherent c cells) xs :
  forallb (verify c) xs=true ->
  fold_right (fun l P => rd d st (ReadZero.id (final l))=value 1 0 /\ P) True xs.
Proof.
  induction xs as [|l xs IH];[intros;exact I|]. cbn [forallb fold_right].
  rewrite andb_true_iff. intros [A B]. exact (conj (clear_lane c C l A) (IH B)).
Qed.
End Lanes.
Lemma quiet start env snapshots j :
 DutTrace.legal start env snapshots (S (S j)) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> word (fst (snapshots (S (S j)))) 235779=0.
Proof.
 intros L R. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose (st:=fst (snapshots (S j))). fold st in H,U.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (DutInput.at_edge _ _ _ _ K) as [f [G [A _]]]. fold st in G.
 destruct (RobCapacity.reset_value _ _ _ _ K) as [b B].
 assert (T:PhysicalGuard.read f st 2 b) by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 B)).
 pose proof (reset_offers _ _ _ _ K R) as D.
 pose proof (rename_zero _ _ _ _ K R) as N.
 assert (V:located 863 451 256533 8) by (vm_compute;auto).
 assert (W:located 848 1138 235779 8) by (vm_compute;auto).
 pose proof (clear_all d f st b H G T V W N D _ (NpcNextCache.cache_ok mask cells) rows checked) as All.
 cbn [fold_right rows final ReadZero.id] in All.
 destruct All as (L0 & L1 & L2 & L3 & L4 & L5 & L6 & L7 & _).
 assert (Row:row_at cells 848 1138=Some (RV.Eqn 235779 8 true None (RV.resize 8 offers))) by (vm_compute;reflexivity).
 assert (E:NS.rhs d st (RV.Eqn 235779 8 true None (RV.resize 8 offers))=value 8 0).
 { unfold NS.rhs,offers,two,join,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr].
   unfold rd in L0,L1,L2,L3,L4,L5,L6,L7. rewrite L0,L1,L2,L3,L4,L5,L6,L7. reflexivity. }
 pose proof (U _ _ _ Row eq_refl eq_refl _ E) as ResultV.
 cbn [RV.lhs] in ResultV. unfold word. rewrite ResultV. reflexivity.
Qed.
Theorem empty_third start env snapshots j :
 DutTrace.legal start env snapshots (S (S (S j))) ->
 DutTrace.signal (env j) reset_n_id 1 0 ->
 Done.count (fst (snapshots (S (S (S j)))))=0.
Proof.
 intros L R. pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobCapacity.reset_value _ _ _ _ K) as [b B].
 rewrite (RobOccupancy.on_trace _ _ _ _ b L B).
 destruct b;[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 pose (st:=fst (snapshots (S (S j)))). fold st in H |- *.
 assert (E:Done.count st=0) by exact (empty_again _ _ _ _ K R).
 destruct (empty _ _ H E) as [N F].
 assert (T:flag st 57664=false).
 { destruct (flag st 57664) eqn:Q;[|reflexivity].
   pose proof (proj1 (RobLaunch.source _ _ _ _ K (conj Q F))) as Z.
   discriminate (Retire.unique _ _ _ _ _ Z R). }
 pose proof (RobCapacity.on_trace _ _ _ _ K) as [V [Used _]].
 fold st in V,Used. rewrite (proj1 (RobCapacity.step _ _ H V)).
 unfold RobCapacity.next_count. rewrite F,T,E.
 pose proof (proj1 (RobRoom.tally_bound _ _ H 8 ltac:(lia))) as Le.
 pose proof (proj1 (RobTally.range (RobTally.take st) 8)) as G.
 unfold RobTally.offer in Le. pose proof (quiet _ _ _ _ K R) as A. fold st in A. rewrite A in Le.
 change (RobTally.tally (RobTally.take st) 8 <= 0) in Le.
 rewrite (RobTally.incoming _ _ H). lia.
Qed.
End ResetOffers.
