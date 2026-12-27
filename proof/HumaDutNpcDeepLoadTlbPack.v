From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDPaths HumaDutPtwNextDSolve
 HumaDutExMulCapture.
Import ArbBus PtwDrobCheck PtwDPaths ExMulCapture.

From Huma Require Import HumaDutNpcDeepStaTlbChain HumaDutNpcDeepStaTlbThreshold.
Import NpcDeepStaTlbChain NpcDeepStaTlbThreshold.

From Huma Require Import HumaDutNpcDeepLoadTlbBits HumaDutStatusBits HumaDutMatchDiagTrace.
Module NpcDeepLoadTlbPack.
Import NpcDeepLoadTlbBits.
Definition idle:=L 0 0 0.
Definition atcol (cs:list NpcDeepLoadTlbBits.column) n:=nth n cs (B idle idle []).
Definition packed p cs:=
 let unit:=fun n=>Wire 1 (direct (root (atcol cs n)) 1) in
 (Cat (Cat (Cat (Wire 10 (t (pageReg p) (regwidth p) (offset_ p+10))) (Cat (unit 21%nat) (unit 20%nat))) (Cat (Cat (unit 19%nat) (unit 18%nat)) (Cat (unit 17%nat) (unit 16%nat)))) (Cat (Cat (Cat (Cat (unit 15%nat) (unit 14%nat)) (Cat (unit 13%nat) (unit 12%nat))) (Cat (Cat (unit 11%nat) (unit 10%nat)) (Cat (unit 9%nat) (unit 8%nat)))) (Cat (Cat (Cat (unit 7%nat) (unit 6%nat)) (Cat (unit 5%nat) (unit 4%nat))) (Cat (Cat (unit 3%nat) (unit 2%nat)) (Cat (unit 1%nat) (unit 0%nat)))))).
Definition mapPA (level:bool) va page lo:=
 if level then parts (bitSlice page (lo+10) (lo+20)) va 10 22
 else parts (bitSlice page lo (lo+20)) va 20 12.
Definition pa st p:=mapPA (large st p) (virtual st p) (word st (id (pageReg p))) (offset_ p).
Definition abit st p n:=
 if Nat.ltb n 22 then src st p n else Z.testbit (word st (id (pageReg p))) (offset_ p+Z.of_nat n-12).
Lemma highbits st p n:0<=offset_ p -> (n<32)%nat -> Z.testbit (pa st p) (Z.of_nat n)=abit st p n.
Proof.
 intros O N. unfold pa,mapPA,abit,src,use_va. destruct (large st p).
 - rewrite StatusBits.part_bit by lia.
   destruct (Nat.ltb n 22) eqn:J;[apply Nat.ltb_lt in J|apply Nat.ltb_ge in J].
   + rewrite (proj2 (Z.ltb_lt (Z.of_nat n) 22) ltac:(lia)),orb_true_r;reflexivity.
   + rewrite (proj2 (Z.ltb_ge (Z.of_nat n) 22) ltac:(lia)).
     replace (offset_ p+20) with (offset_ p+10+10) by lia.
     rewrite MatchDiagTrace.slice_bits by lia.
     rewrite (proj2 (Z.ltb_ge (Z.of_nat n-22) 0) ltac:(lia)),(proj2 (Z.leb_gt 10 (Z.of_nat n-22)) ltac:(lia)).
     replace (Z.of_nat n-22+(offset_ p+10)) with (offset_ p+Z.of_nat n-12) by lia. reflexivity.
 - rewrite StatusBits.part_bit by lia.
   destruct (Nat.ltb n 12) eqn:J;[apply Nat.ltb_lt in J|apply Nat.ltb_ge in J].
   + rewrite (proj2 (Z.ltb_lt (Z.of_nat n) 12) ltac:(lia)),(proj2 (Nat.ltb_lt n 22) ltac:(lia));reflexivity.
   + rewrite (proj2 (Z.ltb_ge (Z.of_nat n) 12) ltac:(lia)),MatchDiagTrace.slice_bits by lia.
     rewrite (proj2 (Z.ltb_ge (Z.of_nat n-12) 0) ltac:(lia)),(proj2 (Z.leb_gt 20 (Z.of_nat n-12)) ltac:(lia)).
     replace (Z.of_nat n-12+offset_ p) with (offset_ p+Z.of_nat n-12) by lia.
     destruct (Nat.ltb n 22);reflexivity.
Qed.
Definition checked f g p gds cs:=validb f (packed p cs) &&
 forallb (fun n=>widthb f (root (atcol cs n)) 1 && verify f g p gds n (atcol cs n)) (seq 0 22).
Lemma restore ps qs p gds cs:
 checked (cache cells ps) (cache inputs qs) p gds cs=true -> checked cell ext p gds cs=true.
Proof.
 unfold checked. rewrite (PtwDSolve.bus_eq ps),!andb_true_iff,!forallb_forall.
 intros [V K]. split;[exact V|]. intros n N. rewrite <-(NpcDeepLoadTlbBits.restore ps qs). unfold widthb,cell;rewrite <- (cache_ok cells ps (ReadZero.page (root (atcol cs n))) (idx (root (atcol cs n)))). exact (K _ N).
Qed.
Lemma locate p cs n:(n<32)%nat ->
 origin (packed p cs) (Z.of_nat n)=
 Some (if Nat.ltb n 22 then (id (root (atcol cs n)),0)
  else (id (pageReg p),offset_ p+Z.of_nat n-12)).
Proof.
 intro N. do 22 (destruct n;[reflexivity|]).
 destruct n;[replace (offset_ p + Z.of_nat 22 - 12) with (0+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 23 - 12) with (1+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 24 - 12) with (2+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 25 - 12) with (3+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 26 - 12) with (4+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 27 - 12) with (5+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 28 - 12) with (6+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 29 - 12) with (7+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 30 - 12) with (8+(offset_ p+10)) by lia;reflexivity|].
 destruct n;[replace (offset_ p + Z.of_nat 31 - 12) with (9+(offset_ p+10)) by lia;reflexivity|].
 lia.
Qed.
Lemma correct d st p gds cs:
 observed d st -> routed d st -> NpcDeepStaTlbThreshold.valid p -> 0<=offset_ p ->
 checked cell ext p gds cs=true -> agree st gds -> val st (packed p cs)=pa st p.
Proof.
 intros H U V O. unfold checked. rewrite andb_true_iff,forallb_forall. intros [T F] G.
 apply valid_ok in T. pose proof (proj1 (evaluate _ _ _ H T)) as A.
 assert (B:0<=pa st p<2^32) by (unfold pa,mapPA;destruct (large st p);
   [exact (range _ _ 10 22 ltac:(lia) ltac:(lia))|exact (range _ _ 20 12 ltac:(lia) ltac:(lia))]).
 assert (W:width (packed p cs)=32) by reflexivity. rewrite W in A.
 apply Z.bits_inj'. intros z Z0. destruct (Z_lt_ge_dec z 32) as [N|N].
 2:{ rewrite <- (Z.mod_small _ _ A),<-(Z.mod_small _ _ B),!Z.mod_pow2_bits_high by lia. reflexivity. }
 set (n:=Z.to_nat z). replace z with (Z.of_nat n) by lia.
 rewrite (highbits st p n O ltac:(lia)),(at_bit st _ (Z.of_nat n) T ltac:(lia)),(locate p cs n ltac:(lia)).
 unfold abit. destruct (Nat.ltb n 22) eqn:Y;[|reflexivity]. apply Nat.ltb_lt in Y.
 destruct (andb_prop _ _ (F n ltac:(apply in_seq;lia))) as [K D].
 pose proof (column_ok _ _ _ _ _ _ H U V Y D G) as J.
 rewrite <-J. unfold flag.
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (size_ok _ _ K))) as X.
 set (a:=id (root (atcol cs n))) in *.
 change (Z.testbit (word st a) 0=(word st a=?1)).
 assert (word st a=0 \/ word st a=1) as [->| ->] by lia;reflexivity.
Qed.
End NpcDeepLoadTlbPack.

