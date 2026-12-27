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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutNpcNextCache HumaDutExLoadAgCheck HumaDutStq.
Module PtwPayload.
Inductive key := Fault | Page | Perm | Level.
Definition width q := match q with Page=>20 | Perm=>8 | _=>1 end.
Definition signal q := match q with
  | Fault=>L 328472 817 478 | Page=>L 177446 817 562
  | Perm=>L 177447 817 563 | Level=>L 177448 817 564 end.
Definition registers (b:bool) (q:key) :=
  match b,q with
  | true, Fault=>Bank (L 271559 874 307) (L 328540 819 105) (L 328534 818 927) (L 381127 8 531) (L 328533 818 755)
      (L 328517 818 441) (L 328515 817 970) (L 328516 818 148) (L 381117 8 521) (L 381116 8 520)
  | true, Page=>Bank (L 271561 874 309) (L 328536 819 103) (L 328525 818 925) (L 381123 8 527) (L 328524 818 753)
      (L 328511 818 439) (L 328509 817 968) (L 328510 818 146) (L 381113 8 517) (L 381112 8 516)
  | true, Perm=>Bank (L 271564 874 312) (L 328535 819 102) (L 328523 818 924) (L 381122 8 526) (L 328522 818 752)
      (L 328508 818 438) (L 328506 817 967) (L 328507 818 145) (L 381111 8 515) (L 381110 8 514)
  | true, Level=>Bank (L 271562 874 310) (L 328539 819 104) (L 328532 818 926) (L 381126 8 530) (L 328531 818 754)
      (L 328514 818 440) (L 328512 817 969) (L 328513 818 147) (L 381115 8 519) (L 381114 8 518)
  | false, Fault=>Bank (L 271550 874 298) (L 328621 819 109) (L 328615 818 931) (L 381164 8 568) (L 328614 818 759)
      (L 328599 818 445) (L 328597 817 974) (L 328598 818 152) (L 381154 8 558) (L 381153 8 557)
  | false, Page=>Bank (L 271552 874 300) (L 328617 819 107) (L 328607 818 929) (L 381160 8 564) (L 328606 818 757)
      (L 328593 818 443) (L 328591 817 972) (L 328592 818 150) (L 381150 8 554) (L 381149 8 553)
  | false, Perm=>Bank (L 271555 874 303) (L 328616 819 106) (L 328605 818 928) (L 381159 8 563) (L 328604 818 756)
      (L 328590 818 442) (L 328588 817 971) (L 328589 818 149) (L 381148 8 552) (L 381147 8 551)
  | false, Level=>Bank (L 271553 874 301) (L 328620 819 108) (L 328613 818 930) (L 381163 8 567) (L 328612 818 758)
      (L 328596 818 444) (L 328594 817 973) (L 328595 818 151) (L 381152 8 556) (L 381151 8 555)
  end.
Definition wiring b q :=
  let f:=registers b q in let l:=signal q in let ch:=channel (client_of b) in
  PtwEdge.circuit f (width q) /\ atwidth l (width q) /\
  proper 1 (Tap 328458 2 (Some ch) 817 812) /\
  drives (src f) (width q) (VExprCond (ctl ch) (op l) (op (flop f))).
Definition pin_of l := Stq.Pin (id l) (page l) (ReadZero.idx l).
Definition line c l w ck e :=
  ExLoadAgCheck.lineb (NpcNextCache.slot c) (pin_of l) w ck e.
Definition verify c a b q :=
  let f:=registers b q in let l:=signal q in let ch:=channel (client_of b) in
  let w:=width q in
  line c (flop f) w true (op (sink f)) &&
  line c (sink f) w false (keep w (op (gate f))) &&
  line c (gate f) w false (VExprCond (node 2) (op (ce f)) (op (hole f))) &&
  NpcNextCache.inputb a (hole f) &&
  line c (ce f) w false (VExprCond (RV.lit 1 1) (op (inner f)) (op (flop f))) &&
  line c (inner f) w false (VExprCond (node 2) (op (guard f)) (op (false_in f))) &&
  NpcNextCache.inputb a (false_in f) &&
  line c (guard f) w false (VExprCond (RV.lit 1 1) (op (src f)) (op (false_en f))) &&
  NpcNextCache.inputb a (false_en f) &&
  NpcNextCache.widthb c l w &&
  line c (src f) w false (VExprCond (ctl ch) (op l) (op (flop f))).
Lemma line_ok c (C:NpcNextCache.coherent c cells) l w ck e :
  line c l w ck e=true ->
  row_at cells (page l) (ReadZero.idx l)=Some (RV.Eqn (id l) w ck None (RV.resize w e)).
Proof.
  intro T. exact (C _ _ _ (ExLoadAgCheck.line_ok _ _ _ _ _ T)).
Qed.
Lemma verify_ok c a b q :
  NpcNextCache.coherent c cells -> NpcNextCache.coherent a inputs ->
  proper 1 (Tap 328458 2 (Some (channel (client_of b))) 817 812) ->
  verify c a b q=true -> wiring b q.
Proof.
  intros C A P. unfold verify. rewrite !andb_true_iff.
  intros [[[[[[[[[[F S] G] X] E] I] Y] R] Z] W] M].
  unfold wiring. split.
  - unfold PtwEdge.circuit,skip. repeat split;
      first [eapply line_ok;[exact C|eassumption] | eapply NpcNextCache.input_ok;[exact A|eassumption]].
  - exact (conj (NpcNextCache.width_ok _ C _ _ W) (conj P (line_ok _ C _ _ _ _ M))).
Qed.
Definition check_all c a :=
  forallb (fun b=>forallb (verify c a b) [Fault;Page;Perm;Level]) [true;false].
Lemma connected b q : wiring b q.
Proof.
  set (c:=NpcNextCache.cache
    (List.repeat false 817 ++ List.repeat true 3 ++ List.repeat false 54 ++ [true]) cells).
  set (a:=NpcNextCache.cache (List.repeat false 8 ++ [true]) inputs).
  refine (verify_ok c a b q (NpcNextCache.cache_ok _ _) (NpcNextCache.cache_ok _ _) _ _).
  - destruct b;vm_compute;repeat constructor;discriminate.
  - assert (T:check_all c a=true) by (vm_compute;reflexivity).
    unfold check_all in T. rewrite forallb_forall in T.
    specialize (T b ltac:(destruct b;cbn;auto)).
    rewrite forallb_forall in T. exact (T q ltac:(destruct q;cbn;auto)).
Qed.
Definition saved st b q := word st (id (flop (registers b q))).
Definition load st q := word st (id (signal q)).
Lemma sample d st b q : observed d st ->
  good d st (width q) (op (src (registers b q)))
    (if push st (client_of b) then load st q else saved st b q).
Proof.
  intro H. destruct (connected b q) as (C & V & P & T).
  pose proof (RobFlags.bit_at _ _ H _ P) as G.
  assert (R:atwidth (flop (registers b q)) (width q)).
  { unfold atwidth,located;rewrite (proj1 C);split;reflexivity. }
  destruct (PhysicalPc.get _ _ H _ _ _ _ R) as [B Y].
  destruct (PhysicalPc.get _ _ H _ _ _ _ V) as [A X].
  fold (load st q) in A,X. fold (saved st b q) in B,Y.
  change (ev d st (ctl (channel (client_of b)))=value 1 (Z.b2z (push st (client_of b)))) in G.
  assert (M:0<=(if push st (client_of b) then load st q else saved st b q)<2^width q)
    by (destruct (push _ _);assumption).
  split;[exact M|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same; [destruct q;cbn;lia|exact M|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite G. unfold ev,op,node. cbn [evalExpr]. unfold rd in X,Y. rewrite X,Y. destruct (push _ _);reflexivity.
Qed.
Theorem update start env snaps j b q :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps j) in let after:=fst (snaps (S j)) in
  saved after b q = if flag (env j) reset_n_id then
    if push st (client_of b) then load st q else saved st b q else 0.
Proof.
  intros L st after. set (en:=flag (env j) reset_n_id).
  destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  assert (U:routed d st).
  { intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w bb addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X). }
  assert (R:rd d st 2 = value 1 (Z.b2z en)).
  { destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
    change (0 <= v < 2) in W. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d st 2 = sfind 2 (env j)) in Z0.
    unfold en,flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity. }
  exact (advance d st a0 after en H U R J D (registers b q) (width q) _
    (proj1 (connected b q)) ltac:(destruct q;cbn;lia) (sample _ _ b q H)).
Qed.
End PtwPayload.
