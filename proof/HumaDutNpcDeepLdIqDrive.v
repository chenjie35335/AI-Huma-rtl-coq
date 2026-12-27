From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbExec.
From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluIssue HumaDutExAluPath3.

From Huma Require Import HumaDutWbRob HumaDutWbRobPacket.

From Huma Require Import HumaDutGprLastAlu HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutNpcDeepLdIqFeed HumaDutGprOpSource HumaDutGprOpIssue
 HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.
From Huma Require Import HumaDutStqFastTypeQBFwdAlu HumaDutStqFastTypeQBFwdReady.
Module NpcDeepLdIqDrive.
Import StqFastTypeQBFwdAlu StqFastTypeQBFwdReady.
Import GprLastAlu StatusBits StqFastTypeQBHeldSelectAlu NpcDeepLdIqFeed.
Lemma drive init env s j q u a b c x y l r :
 DutTrace.legal init env s j -> (0<q<j)%nat -> (u<6)%nat ->
 nth_error (rev WbRob.mapping) u=Some (win u,(l,r)) ->
 flag (fst(s q)) (fire u)=true ->
 (forall v, (q<v<j)%nat -> flag (fst(s v)) (fire u)=false) ->
 (forall v, (q<=v<j)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 GprOpIssue.forwarded (packet (fst(s q)) u) a b ->
 forall tag,GprOpSource.controls a b c tag ->
 src1 (fst(s q)) u=x -> src2 (fst(s q)) u=y ->
 let st:=fst(s j) in flag st (id (WbRob.live (win u)))=true -> selected st u ->
 negb (flag st 236994 && negb (Z.land (pick st 32 (WbRob.slot (win u) 113)) (word st 165934)=?0))=true /\
 WbRobPacket.writes st (win u)=true /\ WbRob.regtag st (win u)=tag /\ execution st c x y (id (ArbExec.result r)).
Proof.
 intros L Q U Route Fire Stop Run Ctrl tag (A0&A1&A2&A3&A4&A5&A6&A7) B0 B1 st A C.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold GprOpIssue.forwarded in Ctrl. rewrite A0,A1,A2,A3,A4,A5,A6,A7 in Ctrl.
 destruct Ctrl as (Ty&F3&F7&Iw&Imm&Pc&Den&Dest).
 destruct (fields _ _ _ _ _ _ L Q U Fire Stop Run) as [(Tag&X&Y&D&W) (P&F&G&PC&V)].
 rewrite F3 in D. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
 rewrite Pc in PC. rewrite Den in V. rewrite Dest in Tag. rewrite B0 in X. rewrite B1 in Y.
 assert (Zero:flag st (id (ExAluIssue.pcsel (extra u)))=false) by (unfold flag,st;rewrite PC;reflexivity).
 pose proof (f_equal (fun v:option (WbRob.winner * WbRob.lane) =>
    match v with Some (_,(_,route)) => id (ArbExec.result route) | _ => 0 end) Route) as J.
 cbn beta iota in J. rewrite <-J.
 destruct u as [|[|[|[|[|[|u]]]]]];[| | | | | |lia].
 - pose proof (triple _ _ H A C) as E.
   destruct (path0 _ _ H E (proj1 C)) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53201) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask0 _ _ H E (proj1 C)). exact (clear0 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   exact (unit0 _ _ _ _ E (proj1 C) (conj (conj D (conj F (conj P (conj W G)))) Zero) X Y).
- pose proof (dual _ _ H (ReadZero.L 53207 322 699) (ReadZero.L 52804 296 96) (ReadZero.L 56811 315 301) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (path1 _ _ H E C) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53210) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask1 _ _ H E C). exact (clear1 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   exact (unit1 _ _ _ _ E C (conj (conj D (conj F (conj P (conj W G)))) Zero) X Y).
 - pose proof (dual _ _ H (ReadZero.L 53215 343 5) (ReadZero.L 52840 296 98) (ReadZero.L 56756 339 154) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (path2 _ _ H E C) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53218) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask2 _ _ H E C). exact (clear2 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   exact (unit2 _ _ _ _ E C (conj (conj D (conj F (conj P (conj W G)))) Zero) X Y).
 - pose proof (dual _ _ H (ReadZero.L 53223 322 703) (ReadZero.L 52877 296 100) (ReadZero.L 56890 315 304) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (path3 _ _ H E C) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53226) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask3 _ _ H E C). exact (clear3 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   exact (unit3 _ _ _ _ E C (conj (conj D (conj F (conj P (conj W G)))) Zero) X Y).
 - 
   destruct (path4 _ _ H A) as (_&T&En).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53232) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask4 _ _ H A). exact (clear4 _ _ H A). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   exact (unit4 _ _ _ _ A (conj (conj D (conj F (conj P (conj W G)))) Zero) X Y).
 - 
   destruct (path5 _ _ H A) as (_&T&En).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53237) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask5 _ _ H A). exact (clear5 _ _ H A). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   exact (unit5 _ _ _ _ A (conj (conj D (conj F (conj P (conj W G)))) Zero) X Y).
Qed.
End NpcDeepLdIqDrive.
