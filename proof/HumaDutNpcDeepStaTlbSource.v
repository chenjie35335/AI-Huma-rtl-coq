From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice.
From Huma Require Import HumaDutPtwNextDChain.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn HumaDutNpcBankCheck HumaDutResultCheck.
Module NpcDeepStaTlbSource.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice PtwDChain NpcDeepStaTlbChainPpn Select.

Record src:=Src {terminal:link;gate:link;vpn:tap;prev:link;relay_of:relay}.
Definition init:=Cat (Cat (Cat (Wire 1 (full (w 90061 130 1129) 1)) (Wire 1 (ReadZero.t (w 271555 874 303) 8 5))) (Cat (Wire 9 (ReadZero.t (w 236235 849 263) 32 22)) (Wire 1 (full (w 271553 874 301) 1)))) (Cat (Cat (Wire 20 (full (w 236237 849 265) 20)) (Wire 1 (full (w 271553 874 301) 1))) (Cat (Wire 20 (full (w 271552 874 300) 20)) (Wire 8 (full (w 271555 874 303) 8)))).
Definition incoming x:=if id (prev x)=?0 then init else Wire 61 (ReadZero.t (prev x) 122 1).
Definition port i:=nth i [
Src (w 288644 541 562) (w 90536 124 177) (ReadZero.t (w 282340 539 857) 86 57) (w 0 0 0) (nth 0 rows (Relay 0 0 0 Stop stage0));
Src (w 287353 750 54) (w 91083 124 178) (ReadZero.t (w 282322 539 858) 86 57) (w 288483 744 538) (nth 1 rows (Relay 0 0 0 Stop stage0));
Src (w 286797 783 209) (w 91629 124 179) (ReadZero.t (w 282306 539 859) 86 57) (w 287192 783 32) (nth 2 rows (Relay 0 0 0 Stop stage0));
Src (w 286171 787 270) (w 92157 124 180) (ReadZero.t (w 282287 539 860) 86 57) (w 286634 787 198) (nth 3 rows (Relay 0 0 0 Stop stage0));
Src (w 285585 794 789) (w 92700 129 685) (ReadZero.t (w 282261 510 1160) 32 12) (w 286013 794 742) (nth 4 rows (Relay 0 0 0 Stop stage0));
Src (w 285056 801 429) (w 93240 129 686) (ReadZero.t (w 282250 510 1164) 32 12) (w 285424 801 383) (nth 5 rows (Relay 0 0 0 Stop stage0));
Src (w 284531 805 188) (w 93975 129 687) (ReadZero.t (w 282239 510 1168) 32 12) (w 284900 805 139) (nth 6 rows (Relay 0 0 0 Stop stage0))]
 (Src (w 0 0 0) (w 0 0 0) (full (w 0 0 0) 1) (w 0 0 0) (Relay 0 0 0 Stop stage0)).
Definition global:=Wire 1 (ReadZero.t (w 271555 874 303) 8 5).
Definition header:=Cat (Wire 9 (ReadZero.t (w 235481 848 840) 32 22)) (Wire 1 (full (w 271553 874 301) 1)).
Definition tail x:=Cat (Cat (Wire 20 (vpn x)) (Wire 1 (full (w 271553 874 301) 1)))
 (Cat (Wire 20 (full (w 271552 874 300) 20)) (Wire 8 (full (w 271555 874 303) 8))).
Definition prefix:=join 12 10 (join 2 1 (RV.lit 1 1) (expr global)) (expr header).
Definition rhs x:=join 61 49 prefix (expr (tail x)).
Definition circuit f x:=NpcBankCheck.busb f global && NpcBankCheck.busb f header &&
 NpcBankCheck.busb f (tail x) && NpcBankCheck.busb f (incoming x) &&
 (width (incoming x)=?61) && NpcBankCheck.widthb f (gate x) 1 &&
 NpcBankCheck.drive f (terminal x) 61 (VExprCond (op (gate x)) (expr (incoming x)) (rhs x)).
Definition ps:=map Z.to_nat [124;129;130;510;539;541;744;750;783;787;794;801;805;848;849;874].
Definition bench f i:=circuit f (port i).
Lemma checked:forallb (bench (ResultCheck.cache (page_mask 0 ps))) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma compose d st w n a b x y :
 good d st w a x -> good d st n b y -> 0<w -> 0<n<2^32 ->
 good d st (w+n) (join (w+n) n a b) (parts x y w n).
Proof.
 intros [_ A] [_ B] W N. split;[apply ArbBus.range;lia|].
 exact (LoadLogic.join_value d st w n a b x y W N A B).
Qed.
Lemma lowbit v z i: 8<=i<29 -> Z.testbit (parts v z 12 49) i=Z.testbit z i.
Proof.
 intro I. assert (E : forall x, Z.testbit (StqWrite.cut x i 1) 0=Z.testbit x i).
 { intro x. unfold StqWrite.cut. rewrite MatchDiagTrace.slice_bits by lia. reflexivity. }
 rewrite <-!E,StqWrite.cut_split by lia.
 now rewrite (proj2 (Z.ltb_lt i 49) ltac:(lia)).
Qed.
Lemma find_ppn i x : 8<=i<29 -> origin (tail x) i=Some(ppn i) /\ origin init i=Some(ppn i).
Proof.
 intro J. replace i with (8+Z.of_nat (Z.to_nat (i-8))) by lia.
 assert (H:(Z.to_nat (i-8)<21)%nat) by lia. revert H.
 generalize (Z.to_nat (i-8)). intros h H. do 21 (destruct h;[split;reflexivity|]);lia.
Qed.
Lemma select d st x: observed d st -> circuit (ResultCheck.cache (page_mask 0 ps)) x=true ->
 valid (incoming x) /\ width (incoming x)=61 /\ valid (tail x) /\
 exists y,word st (id (terminal x))=(if flag st (id (gate x)) then val st (incoming x)
 else parts y (val st (tail x)) 12 49).
Proof.
 intros H A. unfold circuit in A. apply andb_prop in A as [A D]. apply andb_prop in A as [A Y].
 apply andb_prop in A as [A W]. apply Z.eqb_eq in W.
 apply andb_prop in A as [A C]. apply andb_prop in A as [A B]. apply andb_prop in A as [G A].
 apply NpcBankCheck.width_ok in Y. apply NpcBankCheck.drive_ok in D.
 apply NpcBankCheck.bus_ok in C,B,A,G.
 pose proof (evaluate d st _ H C) as I. rewrite W in I.
 assert (O:good d st 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
 pose proof (compose _ _ 1 1 _ _ _ _ O (evaluate d st _ H G) ltac:(lia) ltac:(lia)) as T.
 pose proof (compose _ _ 2 10 _ _ _ _ T (evaluate d st _ H A) ltac:(lia) ltac:(lia)) as U.
 pose proof (compose _ _ 12 49 _ _ _ _ U (evaluate d st _ H B) ltac:(lia) ltac:(lia)) as V.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (tap_bit _ _ H _ _ _ Y) I V)) as F.
 refine (conj C (conj W (conj B _))). eexists. exact F.
Qed.
Lemma source d st x j : observed d st -> circuit (ResultCheck.cache (page_mask 0 ps)) x=true ->
 8<=j<29 -> (id(prev x)<>0 -> sense st (id(prev x),j+1)=sense st (ppn j)) ->
 sense st (id(terminal x),j)=sense st (ppn j).
Proof.
 intros H A J P.
 destruct (select _ _ _ H A) as (C&W&B&y&F).
 change (Z.testbit (word st (id (terminal x))) j=sense st (ppn j)).
 rewrite F. destruct (flag st (id(gate x))).
 - rewrite at_bit by (try exact C;lia). unfold incoming.
   destruct (id(prev x)=?0) eqn:R.
   + rewrite (proj2 (find_ppn j x J)). reflexivity.
   + apply P. now apply Z.eqb_neq.
 - rewrite lowbit by assumption. rewrite at_bit by (try exact B;change (0<=j<49);lia).
   rewrite (proj1 (find_ppn j x J)). reflexivity.
Qed.

End NpcDeepStaTlbSource.
