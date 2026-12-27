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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDutExDivSign.
From Huma Require Import HumaDutExDivWin HumaDutStqWrite.
From Huma Require Import HumaDutExDivBus HumaDutArbIssue HumaDutArbExec HumaDutArbInteger
 HumaDutArbResults HumaDutArbProducer.
Module ExDivRoute.
Import ExDiv ExDivSign ExDivWin ExDivBus.
Definition port_field w i := t (packed w) 193 i.
Definition connected a w index k :=
 exists l r, nth_error (List.combine ArbIssue.lanes ArbExec.routes) index = Some (l,r) /\
  ArbExec.linked l r /\ id (ArbExec.result r) = k /\
  ArbExec.regtag r = port_field w 146 /\ ArbExec.no r = port_field w 160 /\
  existsb (Z.eqb (id (ArbExec.sel r))) [53439;53446] = true /\
  ArbKill.dest_en (snd l) = port_field w 145 /\ ArbKill.deps (snd l) = port_field w 113 /\
  proper 1 (port_field w 145) /\
  drives (ArbKill.valid_in (snd l)) 1 (la (op (any a)) (tap_expr 1 (port_field w 145))).
Lemma checked0 : connected arb0 port0 8 53440.
Proof. eexists; eexists; split;[vm_compute;reflexivity|vm_compute;repeat constructor;discriminate]. Qed.
Lemma checked1 : connected arb1 port1 6 53447.
Proof. eexists; eexists; split;[vm_compute;reflexivity|vm_compute;repeat constructor;discriminate]. Qed.
Lemma choose st x ls rs l r :
 In (l,r) (List.combine ls rs) -> ArbResults.hit st x l r = true ->
 In (ArbInteger.result st r) (ArbResults.outputs_of st x ls rs).
Proof.
 revert rs. induction ls as [|p ps IH]; intros [|q qs] I T; try contradiction.
 cbn [List.combine In] in I. cbn [ArbResults.outputs_of].
 destruct I as [E|I].
 - injection E as -> ->. rewrite T;now left.
 - destruct (ArbResults.hit st x p q);[right|];exact (IH _ I T).
Qed.
Definition permit st w :=
 flag st PhysicalGuard.running && negb (flag st 89879) &&
 negb (flag st 236994 && negb (Z.land (word st (id (deps w))) (word st 165934) =? 0)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Theorem route c a p w index k :
 wired c p w -> priority c a -> ExDivSign.valid p -> connected a w index k ->
 sel st (done c)=true -> sel st (is_half p)=false ->
 word st k = DC.answer (project st c p) /\
 (permit st w = true -> sel st (we p) = true ->
   In (DC.answer (project st c p)) (ArbResults.results st (word st (id (dest p))))).
Proof.
 intros W P V (l & r & J & L & K & T & N & S & R & B & X & Y) C F.
 destruct (winner_value _ _ H _ _ _ _ W P V C F) as (A & _ & M & U & D).
 assert (E:ArbInteger.result st r = DC.answer (project st c p)).
 { unfold ArbInteger.result,ArbInteger.select. rewrite N.
   cbn [existsb] in S. rewrite !orb_false_r in S.
   apply orb_true_iff in S as [S|S]; apply Z.eqb_eq in S;rewrite S;exact M. }
 split.
 - rewrite <- K, (ArbExec.path d st l r H L), (ArbInteger.selected d st H r). exact E.
 - intros Enable Write.
   rewrite <- E. eapply choose;[exact (nth_error_In _ _ J)|].
   unfold permit in Enable. rewrite !andb_true_iff in Enable.
   destruct Enable as [[Run Flush] Kill].
   change ((read_field st w 101 7,read_field st w 146 7,read_field st w 145 1 =? 1)
     = (word st (id (rob p)),word st (id (dest p)),sel st (we p))) in U.
   pose proof (f_equal (fun x:DC.tag => snd (fst x)) U) as Tag.
   pose proof (f_equal (@snd (Z*Z) bool) U) as WE. cbn [fst snd] in Tag, WE. rewrite Write in WE. apply Z.eqb_eq in WE.
   assert (InBit:flag st (id (ArbKill.valid_in (snd l)))=true).
   { apply (ReadRoute.bit_value d st).
     pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ (proj2 (proj2 (proj2 (proj2 (proj2 P))))))) as O.
     unfold sel in A. rewrite A in O.
     pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) X)) as G.
     change (pick st 1 (port_field w 145)=1) in WE. rewrite WE in G.
     exact (logical _ _ H _ _ _ true true Y O G). }
   unfold ArbResults.hit,ArbKill.keep. rewrite R,B,T,Run,Flush,InBit.
   change (pick st 1 (port_field w 145)=1) in WE.
   change (pick st 7 (port_field w 146)=word st (id (dest p))) in Tag.
   change (pick st 32 (port_field w 113)=word st (id (deps w))) in D.
   rewrite WE,Tag,D,Kill,!Z.eqb_refl;reflexivity.
Qed.
End Circuit.
End ExDivRoute.
