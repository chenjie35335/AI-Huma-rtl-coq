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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutMatchPipeEdge.
Module PipelineCell.
Import Bus LoadLogic ReadZero MatchDecodeBus.
Definition enabled:=L 53168 288 67.
Definition running (env:nat->State) (s:nat->IFF) j :=
 powered (env j)=true /\ flag (fst (s j)) 89879=false /\ flag (fst (s j)) PhysicalGuard.running=true.
Definition pins occ stay kept add we allow pass accepted reset :=
 atwidth occ 1 /\ atwidth stay 1 /\
 drives kept 1 (la (op occ) (op stay)) /\
 drives add 1 (VExprBinOp VBinLOr (op kept) (op we)) /\
 atwidth allow 1 /\ drives pass 1 (la (op add) (op enabled)) /\
 drives accepted 1 (la (op pass) (op allow)) /\
 drives reset 1 (ReadZero.keep 1 (op accepted)) /\
 saves occ 1 reset.
Theorem step init env s j occ stay kept add we allow pass accepted reset :
 DutTrace.legal init env s (S j) ->
 atwidth we 1 ->
 pins occ stay kept add we allow pass accepted reset ->
 flag (fst(s(S j))) (id occ)=true <->
 running env s j /\ flag (fst(s j)) (id allow)=true /\
 ((flag (fst(s j)) (id occ)=true /\ flag (fst(s j)) (id stay)=true) \/ flag (fst(s j)) (id we)=true).
Proof.
 intros L W Pins.
 destruct (DutEdge.at_edge _ _ _ _ L) as [g [G D]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 destruct Pins as (V & K & A & B & E & F & C & M & S0).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ K)) as A0.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ B A0 (tap_bit _ _ H _ _ _ W)) as B0.
 assert (Z0:atwidth enabled 1) by (vm_compute;auto).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F B0 (tap_bit _ _ H _ _ _ Z0)) as F0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C F0 (tap_bit _ _ H _ _ _ E)) as C0.
 set (st:=fst (s j)) in *.
 set (ok:=(flag st (id occ) && flag st (id stay) ||
    flag st (id we)) && flag st (id enabled) && flag st (id allow)) in *.
 pose proof (RobHead.g _ _ H _ _ _ 1 _ _ _ (Z.b2z ok) M ltac:(lia) R ltac:(lia)
    ltac:(destruct ok;cbn;lia) C0) as Cap.
 pose proof (RobCursor.capture _ _ _ _ _ _ _ _ _ _ G D S0 (width_of _ _ _ M) ltac:(lia)) as Q.

 unfold flag at 1. rewrite Q. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ Cap).
 assert (K0:atwidth (ReadZero.L 89879 287 110) 1) by (vm_compute;auto).
   assert (Q0:drives enabled 1 (VExprUniOp VUniNot (node 89879))) by (vm_compute;reflexivity).
   assert (E0:PhysicalGuard.read d st 53168 (negb (flag st 89879))).
   { apply (compute _ _ H _ _ _ _ _ _ Q0).
     pose proof (tap_bit _ _ H _ _ _ K0) as A1.
     unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A1.
     cbn [id] in A1. rewrite A1. destruct (flag st 89879);reflexivity. }

 assert (Enable:flag st (id enabled)=negb (flag st 89879)) by exact (ReadRoute.bit_value _ _ _ _ E0).
 assert (Run:flag st PhysicalGuard.running=powered (env j)).
 { unfold flag at 1. unfold word at 1. rewrite (proj2 (Retire.reset_path _ _ _ H R)).
   destruct (powered (env j)); reflexivity. }
 assert (Val: (if powered (env j) then ok else false)=true <->
     running env s j /\ flag st (id allow)=true /\
     ((flag st (id occ)=true /\ flag st (id stay)=true) \/ flag st (id we)=true)).
 { unfold running. fold st. unfold ok. rewrite Run,Enable.
   destruct (powered (env j));[|split;[discriminate|intros [[D0 _] _];discriminate]].
   rewrite !andb_true_iff,orb_true_iff,andb_true_iff,negb_true_iff. split.
   - intros [[Y F0'] A']. exact (conj (conj eq_refl (conj F0' eq_refl)) (conj A' Y)).
   - intros [[_ [F0' _]] [A' Y]]. exact (conj (conj Y F0') A'). }
 refine (iff_trans _ Val). destruct (powered (env j)),ok;reflexivity.
Qed.
Lemma cause init env s j occ stay kept add we allow pass accepted reset :
 DutTrace.legal init env s (S j) ->
 atwidth we 1 ->
 pins occ stay kept add we allow pass accepted reset ->
 flag (fst(s(S j))) (id occ)=true ->
 running env s j /\ flag (fst(s j)) (id allow)=true /\
 ((flag (fst(s j)) (id occ)=true /\ flag (fst(s j)) (id stay)=true) \/ flag (fst(s j)) (id we)=true).
Proof. intros L W P. exact (proj1 (step _ _ _ _ _ _ _ _ _ _ _ _ _ L W P)). Qed.
Lemma previous init env s j occ stay kept add we allow pass accepted reset :
 DutTrace.legal init env s (S j) ->
 atwidth we 1 ->
 pins occ stay kept add we allow pass accepted reset ->
 flag (fst(s(S j))) (id occ)=true ->
 running env s j /\ (flag (fst(s j)) (id we)=true \/ flag (fst(s j)) (id occ)=true).
Proof.
 intros L W P V. destruct (cause _ _ _ _ _ _ _ _ _ _ _ _ _ L W P V) as [R [_ [[X _]|X]]];auto.
Qed.
Lemma retained init env s j occ stay kept add we allow pass accepted reset :
 DutTrace.legal init env s (S j) ->
 atwidth we 1 ->
 pins occ stay kept add we allow pass accepted reset ->
 flag (fst(s(S j))) (id occ)=true ->
 flag (fst(s j)) (id we)=false ->
 flag (fst(s j)) (id occ)=true /\ flag (fst(s j)) (id stay)=true /\ flag (fst(s j)) (id allow)=true.
Proof.
 intros L W P V A. destruct (cause _ _ _ _ _ _ _ _ _ _ _ _ _ L W P V) as [_ [Y [[X K]|X]]].
 - exact (conj X (conj K Y)).
 - congruence.
Qed.
End PipelineCell.
