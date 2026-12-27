From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
Import Bus ReadZero.

From Huma Require Import HumaDutArbBus HumaDutLoadCore HumaDutStqWrite.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutCsrIrq.
Import ReadZero.

From Huma Require Import HumaDutNpcDeepJalPdVector HumaDutReadRoute HumaDutRobDoneGrant
 HumaDutReclaim.

Module NpcDeepJalIqStop.
Definition stop i:=Tap (nth (Z.to_nat i) [173486;173488;173489;173490;173491;173492;173493] 0)
 1 None 327 (nth (Z.to_nat i) [21;16;14;12;10;8;6]%nat 0%nat).
Definition pin1 i:=Wire 1 (stop i).
Definition pair i:=Cat (pin1 (i+1)) (pin1 i).
Definition half:=Cat (pair 2) (pair 0).
Definition pack l:=nth (Z.to_nat l) [Zero 8;Zero 8;Cat (Zero 6) (pair 0);Cat (Cat (Zero 5) (pin1 2)) (pair 0);
 Cat (Zero 4) half;Cat (Cat (Zero 3) (pin1 4)) half;Cat (Cat (Zero 2) (pair 4)) half;
 Cat (Cat (Cat (Zero 1) (pin1 6)) (pair 4)) half] (Zero 8).
Definition red l:=nth (Z.to_nat l) [0;173486;173496;173500;173503;173506;173509;173512] 0.
Definition inv l:=nth (Z.to_nat l) [0;173494;173497;173501;173504;173507;173510;173513] 0.
Definition fresh l:=nth (Z.to_nat l) [173474;173495;173498;173502;173505;173508;173511;173514] 0.
Definition raw_valid l:=173474+l.
Lemma checks l:1<l<8 -> ArbBus.valid (pack l) /\ ArbBus.width (pack l)=8 /\
 row_at cells 332 (Z.to_nat (1+l))=Some (assignment (red l) 1 (VExprUniOp VUniOr (expr (pack l)))).
Proof.
 intros L. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as n.
 do 2 (destruct n;[lia|]). do 6 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma locate l i:1<l<8 -> 0<=i<l -> field (pack l) i 1=Some (Some (stop i)).
Proof.
 intros L I. replace l with (Z.of_nat (Z.to_nat l)) by lia. replace i with (Z.of_nat (Z.to_nat i)) by lia.
 remember (Z.to_nat l) as n. remember (Z.to_nat i) as m.
 do 2 (destruct n;[lia|]). do 6 (destruct n;[do 7 (destruct m;[first [vm_compute;reflexivity|lia]|]);lia|]);lia.
Qed.
Definition neg l:=L (inv l) (if Z.eqb l 1 then 332 else 338)%nat (if Z.eqb l 1 then 2%nat else Z.to_nat (9+l)).
Definition outlink l:=L (fresh l) (if Z.eqb l 1 then 338 else 342)%nat (if Z.eqb l 1 then 10%nat else Z.to_nat (34+l)).
Lemma select_lane l:0<l<8 ->
 drives (neg l) 1 (VExprUniOp VUniNot (node (red l))) /\ drives (outlink l) 1 (la (node (raw_valid l)) (node (inv l))) /\
 located 129 (Z.to_nat (827+4*l)) (raw_valid l) 1.
Proof.
 intros L. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as n.
 destruct n;[lia|]. do 7 (destruct n;[vm_compute;repeat split;reflexivity|]);lia.
Qed.
Theorem cutoff d st l i: observed d st -> 0<=l<8 -> 0<=i<l ->
 flag st (key (stop i))=true -> flag st (fresh l)=false.
Proof.
 intros H L I S.
 assert (R:PhysicalGuard.read d st (red l) true).
 { destruct (Z.eq_dec l 1) as [->|N].
   - replace i with 0 in S by lia. pose proof (tap_bit d st H 173486 327 21 ltac:(vm_compute;auto)) as E.
     change (flag st 173486=true) in S. now rewrite S in E.
   - assert (B:1<l<8) by lia. destruct (checks _ B) as [A [W T]].
     pose proof (ArbBus.evaluate d st _ H A) as V. rewrite W in V.
     apply (NpcDeepJalPdVector.nonzero d st _ _ _ _ _ i H ltac:(lia) T V). rewrite <-Reclaim.extract by lia.
     change ((StqWrite.cut (val st (pack l)) i 1=?1)=true). rewrite (ArbBus.slice d st _ i 1 _ H A ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) (locate _ _ B I)). exact S. }
 destruct (select_lane l ltac:(lia)) as [X [Y Z]].
 pose proof (RobGrant.logical_not d st H _ _ _ _ true X R) as P.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ false Y (tap_bit _ _ H _ _ _ Z) P) as G.
 rewrite andb_false_r in G. exact (ReadRoute.bit_value _ _ _ _ G).
Qed.
End NpcDeepJalIqStop.
