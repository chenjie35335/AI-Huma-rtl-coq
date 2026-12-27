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
Module Npc.
(* Compact ROB window: bit 146 is valid, bits 145:114 hold the
   diagnostic/branch result, bits 4:0 hold the instruction type. *)
Definition rob i off := Tap (Dest.row i) 147 (Some off) 217 (42+i).
Definition ty st i := pick st 5 (rob i 0).
Definition target st i := pick st 32 (rob i 114).
Definition ctl st i := ((ty st i =? 4) || (ty st i =? 1)) || (ty st i =? 2).
Definition ftq i := nth i pc_in (Tap 0 0 None 0 0).
Definition npc i := nth i nextpc_in (Tap 0 0 None 0 0).
Definition rvc i := nth i [130325;130405;130544;130726;130806;130932;131100;131214] 0.
Definition length_id i := nth i [173660;173674;173688;173701;173715;173729;173743;173756] 0.
Definition fall i := nth i [173661;173675;173689;173703;173716;173730;173744;173757] 0.
Definition diag i := nth i [158393;158394;158396;158397;158398;158399;158400;158401] 0.
Definition redirect i := nth i [173655;173669;173683;173697;173710;173724;173738;173752] 0.
Definition local_pc i := nth i [173662;173676;173690;173704;173717;173731;173745;173758] 0.
Definition is_br i := nth i [173651;173665;173678;173692;173706;173720;173734;173747] 0.
Definition is_jalr i := nth i [173654;173668;173682;173695;173709;173723;173737;173751] 0.
Definition is_direct i := nth i [173653;173667;173681;173694;173708;173722;173736;173750] 0.
Definition pg i := nth i [218;218;219;219;219;220;220;221]%nat 0%nat.
Definition ix i := nth i [379;780;164;569;976;399;810;247]%nat 0%nat.
Definition plus_idx i := nth i [63;71;78;85;92;99;106;113]%nat 0%nat.
Definition eq_type i v := VExprBinOp VBinEq (tap_expr 5 (rob i 0)) (RV.lit 5 v).
Definition either a b := VExprBinOp VBinLOr (node a) (node b).
Definition cert i :=
  proper 5 (rob i 0) /\ proper 32 (rob i 114) /\
  located (page (ftq i)) (index (ftq i)) (key (ftq i)) 32 /\
  located (page (npc i)) (index (npc i)) (key (npc i)) 32 /\
  located 251 (89+29*i) (rvc i) 1 /\
  row_at cells (pg i) (ix i) = Some (assignment (is_br i) 1 (eq_type i 4)) /\
  row_at cells (pg i) (S (ix i)) = Some (assignment (is_br i+1) 1 (eq_type i 1)) /\
  row_at cells (pg i) (S (S (ix i))) = Some (assignment (is_jalr i) 1 (eq_type i 2)) /\
  row_at cells (224+3*i) 6 = Some (assignment (is_direct i) 1 (either (is_br i) (is_br i+1))) /\
  row_at cells 247 (171+23*i) = Some (assignment (redirect i) 1 (either (is_direct i) (is_jalr i))) /\
  row_at cells 266 (52+13*i) = Some (assignment (length_id i) 32
    (VExprCond (node (rvc i)) (RV.lit 32 2) (RV.lit 32 4))) /\
  row_at cells 268 (plus_idx i) = Some (assignment (fall i) 32
    (VExprBinOp VBinAdd (node (key (ftq i))) (node (length_id i)))) /\
  row_at cells 381 (585+i) = Some (assignment (diag i) 32
    (VExprCond (node 89879) (node 158389) (tap_expr 32 (rob i 114)))) /\
  row_at cells 383 (748+2*i) = Some (assignment (local_pc i) 32
    (VExprCond (node (redirect i)) (node (diag i)) (node (fall i)))) /\
  row_at cells (page (npc i)) (index (npc i)) = Some (assignment (key (npc i)) 32
    (VExprCond (node 89879) (node 158389) (node (local_pc i)))).

Definition step st i := branch (word st (rvc i)) 2 4.
Definition advance st i := (prior st i pc pc_in + step st i) mod 2^32.
Definition result st i :=
  branch (word st 89879) (word st 158389)
    (if ctl st i then target st i else advance st i).

Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation R := (rd d st).
Lemma tests i k p n v :
  proper 5 (rob i 0) -> 0 <= v < 2^5 ->
  row_at cells p n = Some (assignment k 1 (eq_type i v)) ->
  R k = value 1 (Z.b2z (ty st i =? v)).
Proof.
  intros T V A. destruct (good_tap _ _ H 5 _ ltac:(lia) T) as [B E].
  fold (ty st i) in B,E. apply (compute _ _ H _ _ _ _ _ _ A).
  unfold eq_type, ev, RV.resize, RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
  change (value 1 (Z.land ((Z.b2z (ty st i mod 2^5 =? v mod 2^5) mod 2^1) mod 2^1) 1)
          = value 1 (Z.b2z (ty st i =? v))).
  rewrite (Z.mod_small _ _ B),(Z.mod_small _ _ V).
  destruct (ty st i =? v);reflexivity.
Qed.
Lemma either_ok a b x y k p n :
  row_at cells p n = Some (assignment k 1 (either a b)) ->
  R a = value 1 (Z.b2z x) -> R b = value 1 (Z.b2z y) ->
  holds d st k 1 (Z.b2z (x || y)).
Proof.
  intros A X Y. split; [destruct x,y;cbn;lia|].
  apply (compute _ _ H _ _ _ _ _ _ A).
  unfold ev,either,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X,Y.
  rewrite X,Y. destruct x,y;reflexivity.
Qed.

Lemma size_ok i :
  located 251 (89+29*i) (rvc i) 1 ->
  row_at cells 266 (52+13*i) = Some (assignment (length_id i) 32
    (VExprCond (node (rvc i)) (RV.lit 32 2) (RV.lit 32 4))) ->
  holds d st (length_id i) 32 (step st i).
Proof.
  intros T A. destruct (get _ _ H _ _ _ _ T) as [B X].
  change (0 <= word st (rvc i) < 2) in B.
  assert (Z : word st (rvc i) = 0 \/ word st (rvc i) = 1) by lia.
  split; [unfold step,branch; destruct (word st (rvc i) =? 0);cbn;lia|].
  apply (compute _ _ H _ _ _ _ _ _ A).
  unfold ev,node,RV.resize,RV.cast,step. cbn [evalExpr]. unfold rd in X.
  rewrite X. destruct Z as [-> | ->];reflexivity.
Qed.
Lemma add_ok k p n a b x y :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinAdd (node a) (node b))) ->
  holds d st a 32 x -> holds d st b 32 y -> holds d st k 32 ((x+y) mod 2^32).
Proof.
  intros A [X E] [Y F]. split; [apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H _ _ _ _ _ _ A).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in E,F. rewrite E,F.
  change (value 32 (Z.land (((x mod 2^32+y mod 2^32) mod 2^32) mod 2^32) (Z.ones 32))
          = value 32 ((x+y) mod 2^32)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma diag_ok i b x :
  proper 32 (rob i 114) ->
  row_at cells 381 (585+i) = Some (assignment (diag i) 32
    (VExprCond (node 89879) (node 158389) (tap_expr 32 (rob i 114)))) ->
  holds d st 89879 1 b -> holds d st 158389 32 x ->
  holds d st (diag i) 32 (branch b x (target st i)).
Proof.
  intros T A [B G] [X E]. destruct (good_tap _ _ H 32 _ ltac:(lia) T) as [Y F].
  fold (target st i) in Y,F.
  assert (K : 0 <= branch b x (target st i) < 2^32)
    by (unfold branch;destruct (b =? 0);assumption).
  split; [exact K|]. apply (compute _ _ H _ _ _ _ _ _ A).
  apply Pack.resize_same;[lia|exact K|].
  unfold ev,node. cbn [evalExpr]. unfold rd in G,E. unfold ev in F.
  rewrite G,E,F. change (0 <= b < 2) in B.
  assert (b=0 \/ b=1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma decoded i :
  cert i -> prior st i pc pc_in = word st (key (ftq i)) ->
  word st (key (npc i)) = result st i.
Proof.
  intros (T & D & P & N & C & E4 & E1 & E2 & L & U & W & A & R & M & F) Eq.
  pose proof (tests i _ _ _ 4 T ltac:(cbn;lia) E4) as B4.
  pose proof (tests i _ _ _ 1 T ltac:(cbn;lia) E1) as B1.
  pose proof (tests i _ _ _ 2 T ltac:(cbn;lia) E2) as B2.
  pose proof (either_ok _ _ _ _ _ _ _ U (proj2 (either_ok _ _ _ _ _ _ _ L B4 B1)) B2) as CT.
  pose proof (get d st H 89879 1 287 110 ltac:(vm_compute;auto)) as FL.
  pose proof (get d st H 158389 32 380 153 ltac:(vm_compute;auto)) as RED.
  pose proof (diag_ok _ _ _ D R FL RED) as DG.
  pose proof (add_ok _ _ _ _ _ _ _ A (get _ _ H _ _ _ _ P) (size_ok _ C W)) as AD.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ M CT DG AD) as LOC.
  pose proof (proj2 (mux _ _ H _ _ _ _ _ _ _ _ _ F FL RED LOC)) as OUT.
  pose proof (proj2 (get _ _ H _ _ _ _ N)) as ID.
  fold (ctl st i) in OUT. rewrite ID in OUT. injection OUT as Q.
  rewrite Q. unfold result,advance. rewrite Eq. unfold branch.
  destruct (word st 89879 =? 0), (ctl st i);reflexivity.
Qed.
End Run.
End Npc.
