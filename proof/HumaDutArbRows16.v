From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows16.
Definition lines64 := [
  Path (L 39896 7 479) (L 39897 25 993) (L 39932 92 92) (L 39933 190 623);
  Path (L 39894 7 351) (L 39895 25 865) (L 39930 91 4) (L 39931 189 75);
  Path (L 39892 7 223) (L 39893 25 737) (L 39928 89 68) (L 39929 163 278);
  Path (L 39890 7 95) (L 39891 25 609) (L 39926 88 36) (L 39927 162 150);
  Path (L 39888 6 1386) (L 39889 25 481) (L 39924 87 4) (L 39925 161 204);
  Path (L 39886 6 1258) (L 39887 25 353) (L 39922 85 68) (L 39923 160 153);
  Path (L 39884 6 1130) (L 39885 25 225) (L 39920 84 36) (L 39921 157 43);
  Path (L 39881 6 1002) (L 39883 25 97) (L 39918 83 4) (L 39919 155 74);
  Path (L 39879 6 874) (L 39880 24 1098) (L 39916 81 68) (L 39917 133 108);
  Path (L 39877 6 746) (L 39878 24 970) (L 39914 80 36) (L 39915 130 839);
  Path (L 39875 6 618) (L 39876 24 842) (L 39912 79 4) (L 39913 129 416);
  Path (L 39873 6 490) (L 39874 24 714) (L 39909 77 68) (L 39911 123 963);
  Path (L 39871 6 362) (L 39872 24 586) (L 39907 76 36) (L 39908 121 267);
  Path (L 39869 6 234) (L 39870 24 458) (L 39905 75 4) (L 39906 118 270);
  Path (L 39867 6 106) (L 39868 24 330) (L 39903 73 68) (L 39904 114 452);
  Path (L 39865 5 1207) (L 39866 24 202) (L 39901 72 36) (L 39902 107 776);
  Path (L 39863 5 1079) (L 39864 24 74) (L 39899 71 4) (L 39900 103 1029);
  Path (L 39861 5 951) (L 39862 23 975) (L 39898 69 102) (L 39898 69 102)].
Definition lines65 := [
  Path (L 39971 7 480) (L 39972 25 994) (L 40007 92 94) (L 40008 190 624);
  Path (L 39969 7 352) (L 39970 25 866) (L 40005 91 5) (L 40006 189 76);
  Path (L 39967 7 224) (L 39968 25 738) (L 40003 89 69) (L 40004 163 279);
  Path (L 39964 7 96) (L 39965 25 610) (L 40001 88 37) (L 40002 162 151);
  Path (L 39962 6 1387) (L 39963 25 482) (L 39999 87 5) (L 40000 161 205);
  Path (L 39960 6 1259) (L 39961 25 354) (L 39997 85 69) (L 39998 160 154);
  Path (L 39958 6 1131) (L 39959 25 226) (L 39995 84 37) (L 39996 157 44);
  Path (L 39956 6 1003) (L 39957 25 98) (L 39992 83 5) (L 39993 155 75);
  Path (L 39954 6 875) (L 39955 24 1099) (L 39990 81 69) (L 39991 133 109);
  Path (L 39952 6 747) (L 39953 24 971) (L 39988 80 37) (L 39989 130 840);
  Path (L 39950 6 619) (L 39951 24 843) (L 39986 79 5) (L 39987 129 417);
  Path (L 39948 6 491) (L 39949 24 715) (L 39984 77 69) (L 39985 123 964);
  Path (L 39946 6 363) (L 39947 24 587) (L 39982 76 37) (L 39983 121 268);
  Path (L 39944 6 235) (L 39945 24 459) (L 39980 75 5) (L 39981 118 271);
  Path (L 39942 6 107) (L 39943 24 331) (L 39978 73 69) (L 39979 114 453);
  Path (L 39940 5 1208) (L 39941 24 203) (L 39976 72 37) (L 39977 107 777);
  Path (L 39938 5 1080) (L 39939 24 75) (L 39974 71 5) (L 39975 103 1030);
  Path (L 39936 5 952) (L 39937 23 976) (L 39973 69 103) (L 39973 69 103)].
Definition lines66 := [
  Path (L 40045 7 481) (L 40046 25 995) (L 40082 92 96) (L 40083 190 625);
  Path (L 40043 7 353) (L 40044 25 867) (L 40080 91 6) (L 40081 189 77);
  Path (L 40041 7 225) (L 40042 25 739) (L 40077 89 70) (L 40079 163 280);
  Path (L 40039 7 97) (L 40040 25 611) (L 40075 88 38) (L 40076 162 152);
  Path (L 40037 6 1388) (L 40038 25 483) (L 40073 87 6) (L 40074 161 206);
  Path (L 40035 6 1260) (L 40036 25 355) (L 40071 85 70) (L 40072 160 155);
  Path (L 40033 6 1132) (L 40034 25 227) (L 40069 84 38) (L 40070 157 45);
  Path (L 40031 6 1004) (L 40032 25 99) (L 40067 83 6) (L 40068 155 76);
  Path (L 40029 6 876) (L 40030 24 1100) (L 40065 81 70) (L 40066 133 110);
  Path (L 40027 6 748) (L 40028 24 972) (L 40063 80 38) (L 40064 130 841);
  Path (L 40025 6 620) (L 40026 24 844) (L 40061 79 6) (L 40062 129 418);
  Path (L 40023 6 492) (L 40024 24 716) (L 40059 77 70) (L 40060 123 965);
  Path (L 40021 6 364) (L 40022 24 588) (L 40057 76 38) (L 40058 121 269);
  Path (L 40018 6 236) (L 40020 24 460) (L 40055 75 6) (L 40056 118 272);
  Path (L 40016 6 108) (L 40017 24 332) (L 40053 73 70) (L 40054 114 454);
  Path (L 40014 5 1209) (L 40015 24 204) (L 40051 72 38) (L 40052 107 778);
  Path (L 40012 5 1081) (L 40013 24 76) (L 40049 71 6) (L 40050 103 1031);
  Path (L 40010 5 953) (L 40011 23 977) (L 40047 69 104) (L 40047 69 104)].
Definition lines67 := [
  Path (L 40121 7 482) (L 40122 25 996) (L 40157 92 98) (L 40158 190 626);
  Path (L 40119 7 354) (L 40120 25 868) (L 40155 91 7) (L 40156 189 78);
  Path (L 40117 7 226) (L 40118 25 740) (L 40153 89 71) (L 40154 163 281);
  Path (L 40115 7 98) (L 40116 25 612) (L 40151 88 39) (L 40152 162 153);
  Path (L 40112 6 1389) (L 40113 25 484) (L 40149 87 7) (L 40150 161 207);
  Path (L 40110 6 1261) (L 40111 25 356) (L 40147 85 71) (L 40148 160 156);
  Path (L 40108 6 1133) (L 40109 25 228) (L 40145 84 39) (L 40146 157 46);
  Path (L 40106 6 1005) (L 40107 25 100) (L 40143 83 7) (L 40144 155 77);
  Path (L 40104 6 877) (L 40105 24 1101) (L 40141 81 71) (L 40142 133 111);
  Path (L 40101 6 749) (L 40102 24 973) (L 40139 80 39) (L 40140 130 842);
  Path (L 40099 6 621) (L 40100 24 845) (L 40137 79 7) (L 40138 129 419);
  Path (L 40097 6 493) (L 40098 24 717) (L 40135 77 71) (L 40136 123 966);
  Path (L 40095 6 365) (L 40096 24 589) (L 40133 76 39) (L 40134 121 270);
  Path (L 40093 6 237) (L 40094 24 461) (L 40130 75 7) (L 40131 118 273);
  Path (L 40091 6 109) (L 40092 24 333) (L 40128 73 71) (L 40129 114 455);
  Path (L 40089 5 1210) (L 40090 24 205) (L 40126 72 39) (L 40127 107 779);
  Path (L 40087 5 1082) (L 40088 24 77) (L 40124 71 7) (L 40125 103 1032);
  Path (L 40085 5 954) (L 40086 23 978) (L 40123 69 105) (L 40123 69 105)].
Local Lemma checked :
  ArbCheck.verified 64%nat lines64 /\
  ArbCheck.verified 65%nat lines65 /\
  ArbCheck.verified 66%nat lines66 /\
  ArbCheck.verified 67%nat lines67.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;false;true;true;true;false;true;true;true;false;true;
    true;true;false;true;true;true;false;true;true;true;false;true;true;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert64 : exists r, nth_error PrfUpdate.rows 64 = Some r /\ wiring 64 r lines64.
Proof. exact (proj1 checked). Qed.
Lemma cert65 : exists r, nth_error PrfUpdate.rows 65 = Some r /\ wiring 65 r lines65.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert66 : exists r, nth_error PrfUpdate.rows 66 = Some r /\ wiring 66 r lines66.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert67 : exists r, nth_error PrfUpdate.rows 67 = Some r /\ wiring 67 r lines67.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows16.
