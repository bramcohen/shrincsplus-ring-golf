import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,44,26⟩
def factors := Factors.ofNum 5022 8796 5623

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d514408c1531c0700d514408c1531c070000000000000000000d714408c1531c0700d714408c1531c070000000000000000000d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨337,65538,0xd5c7ea7432a0076000000000000000000000000000000000000d728858d0cf96a1000000000000000000000000000000000000d757624a052cff300d9093a9484b952700d501c9a18b6468800d962029d2233a8700d55836a2f3a01bd00d9d7de15dd38e5600d5c86c2a0fd62a800db3961ef113fc7300d72a2864a2973e200db9759202d7c2c500d763824b31468f500dba9abfecb508b000d1461bf88610954000000000000000000000000000000000000d7e4440df81e3fe000000000000000000000000000000000000d93ac9f10ff8b69000000000000000000000000000000000000d96bcb2a584ba1300d736b3613546fad00d711fa36225c60b00d79eaade95a726900d76dbd76417ad5c00d9143cfc928aac500d7e4cf541e03c0f00d96e6a06568980d00d93c8baa4abe8db00d9d90a0aa646e8100d978d0079a8593e00d9ccefb411fa04e00d32894f96101497⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨539,65538,0xd95369254962be000d9187316040c58600d9705636324394c00d92dcb064e9d3a100d97f605f0f1fbf600d930bee50d8f6fb00d9704321d0099e200d90f62e82b1c93d00d91711d1570be8400d714f967839507a00d388d32f8c9554b00cf5eeee64d8ad84⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨448,69465,0xd77bea34e843b2600d7814e86c61706f00d784d914bd9fb7100d5b87021f59003600d5ded050f50e22f00d5f4ae00843752700cf8b664bdfbbb8d00d300d256668ffe100d3568f9b85cb22000dd35d03a88a76bf00d90e9d0f47a978500dd1bf16432593e100d7e7ec0ed3a476200dbe177ddd37002700d78742b5e7bec2d00db667094f42647900d701470bdd35bcf00d988c16501ce18500d38b08be516e59e00d3618ac32d3b66e00c98a34e1657284700d77c4fa2fa862be00d781b3f4d85980700d7853e82cfe230800d5b9069025b2e3900d5df66bf253103200d5f5446eb45a32900cf8df8bc55cef9000d30176f28414ce300d3573437a34ff2200db730e81ce807f400d90edd7a44c9ef100db552919c55a79200d7e862f8d65248b00db22246015b858100d787a823fa013c400d9b1f580828690e00d7019242f5472d000d7dcee4033d145b00d38bad5a6ef329f00d18f01b97ae22f400c98ecdaf4213e56⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨608,77028,0xd5628d5bd214f7200d567f930fd411370000000000000000000d363c7b81bd01c400d3823c265aa01d80000000000000000000cd1fe5419b7c11b00cf42da1923fa19600db82ab2954d947b00d74586781c1093200db3db58b273333000d7059da1e737fd900d9db00cf86db34200d56bb64555cfc2300d933594bff2997b00d39643819ecd66f00d71b499ec44c7e700cfd400b8ac6e4fc00cf0d4c3d47672dd00c5cca1275ddb9980000000000000000000d5633f276a138e200d568ac28d092f8b0000000000000000000d36474ab23f985900d382ef2113752660000000000000000000cd1fe4334269cbd00cf430c45d69af8700d9d26272c2058fc00d74626b48e0f64600d980c7cb6033c9000d7061f3039820a600d9208ffb926db9f00d56c6a09b4e006c00d7773faeb9616b100d396fa4fe9a7d9e00d55b441bb6d962600cfd451ed292daf600cd3f28bcf5ce94d00c59b1bd9a55e589⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨546,82348,0xd3178bac67edbae000000000000000000000000000000000000d100a52618a0343000000000000000000000000000000000000c9da5bca4e7c7c100d96fb7e7a9fcc5c00d52de4c865cb19100d919866648777f400d3c236a3a6902d800d7828fc56068a1f00d31b6a5330bd21400d5c2c77fad8274c00d114a0a146194e400d364737af1add5700cbd22b0acc74b0a00cb3c75d6c99f3c600c1b50c3c4f85f74000000000000000000000000000000000000d3182050f978f5e000000000000000000000000000000000000d100ce830bb1a87000000000000000000000000000000000000c9d18b99a642c0200d7bd969ef9c02f900d52eb2f57bbc74800d756c272fd4e6f700d3c3563fe6a84fd00d5d853a7618c31d00d31c0099eff52d900d5150577410d90500d114d08e93b805600d1b8e73bb73805800cbcdfc0ddffd50b00c982dd1e5473dd900c189f6cf6c4c2a8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨574,86521,0xd564bfd6d86043e00d1d9d529c9bdbb400d5043b3acbd829700d14cfb9eadb8ef900d34e8e1c30fe96200cf805e24858e98500d165369d54891c500cd462ec3bb2dc5300cde5326ed1c107200c76ed4c8a8c2f4a00c58e8f7d342591700bd4715d8ec71abf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨456,90324,0xcbb0496aa8800d000cbbde356c927dae00cbc6d22a80f7a3600c90ba76a3ebdaa800c939c7399022a7a00c9540f27600230b56c10c885a439894a00c34c92b126a087500c3be20d22dae61700d39a64aeb3c40bd00cf44d9ca4730d0f00d31b792c9f495bb00cdb07e5d6ee96ba00d15314aa9c5da8800cbcce82a7cb80b800cf4664969f1ee2700c964bc74ce16b6700cb729539ef3f1cf00c501cffdaf10e2500c319d701256557200b9afef9df861a5300cbb40d33a4ff3ef00cbc1a71fc5a70cd00cbca95f37d76d5400c90f1511f907db900c93d34e14a6cd8b00c9577ccf1a4c61b56c11f57626ff51bf00c352e33bad1cf7300c3c4715cb42ad1600d36ed03f9d63ffd00cf47314ec5664f300d1fdf1efed99b0100cdb3ae882b76ce700d132a3b2537b0d700cbd0abf379373d400cf2a63844a514b200c9682a1c8860e7900cb5bd3d4e19734900c504f842f24f1a400c3054afcd25a52600b9c0851e0ad07d0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨520,93228,0xc7f6c9b18dead1e00c902fc919add6890000000000000000000c54082509bd446800c574bc3eeaf66300000000000000000000bda4f0e30c6476300bfb5fa8f499355a00cffef3291df903400cb8f3ebbe25bea500cf55e6850157a0e00cb0118dd4ed052e00cd8bee2833063a200c90845f8553dcea00cb783b6918c1b2100c59791105f790ad00c7d06f1d08bb42e00c13a658eab8d3e500bf665846e87ea5a00b70837e85f1652d0000000000000000000c7ffc9ff0eb1b5100c90787dd26b7d270000000000000000000c54839ef1955f2400c57cba3a16ee09c0000000000000000000bdc4d6c8e50ff1200bfc6218fcba4dd100cfc9b74ed8d643400cb954804e1e736600cf3442285ae4d7000cb0522b9458a83d00cd66a9e227548a700c90cd8db782125000cb57b9687e61c2d00c59fbbb1bf17a6200c7ae9ea1fc0c7eb00c143116caee791800bf4ce628ad6d84b00b7108e7b40ae0ef⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨597,94548,0xc528af41ede5b09000000000000000000000000000000000000c19af847de9ec65000000000000000000000000000000000000bb5a7815294f33100cd2cf6d10de066e00c7d39735ff6e36200cb8dd25219337b400c729a0dd1bc620600c9c8a1de4b14a0300c52fa9525af66f300c7b2806cf8d2d3900c1d0c55f9134b9400c51169f0baf2e1900bd416b1ffd192aa00bb9fc930d3259d600b314770fad00d3a000000000000000000000000000000000000c537dbadb42feb8000000000000000000000000000000000000c1b637045162b84000000000000000000000000000000000000bb942dc6864b84e00cfd9a2ec3eb686100c7e80b0dbe629e100cf39082e79b472200c7371c4fb636ae300cd674ede5a340aa00c53eec524aa0aab00cb55e4edbf0a64500c1ec9b21cd3d02900c7ae4798b834fa800bd5fe42c3869ced00bf472adf5b24e9100b3420a597493873⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1350,95086,0xcd116b26b50ac5f00c521ebd7099429800cb6742a4961707b00c37056877a2ff7b00c998d394882ed4900c1774fc0d29940b00c77dcd8b661f6ea00bf18b6a3656403e00c3c6d7d075ce39c00b95af45065593e100bb52a363ff5916f00af5fcf5a5479029⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨757,110780,0xbf4c1925497d92700bf585651865f9bf00bf606018c3d3b9400bb5ac22bf120ddd00bb966e03a4367f100bbb86dfb1d8c40c56b373fbeb993ccf300b58bd1c390aa54600b707c04f9f4384a00c933be71bb8522100c3836a2b7341e5b00c75af16c4f694d500c1a32542b4f09ad00c54fa90d70d246100bf65da0c1bcf78400c309142bf61e79d00bbce0134c145d6900bf06329d7975e2600b7300bf950dd54c00b593719a0e928eb00abe1cb90e6cdf9d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,108914,0xbb6ffa5473db50000bb7c539d8d201c10000000000000000000b79d74644ace9f700b7e10f4624ae8f50000000000000000000b10561659144c8800b1fdbd4140fc54a00c54291829f6720c00bf91b868b0701fc00c371eb2c5ebe0bf00bdbad56958be80300c16ead5c89f9aad00bb84f1d9b9af9ad00bf2e58c3056551700b90712b82aa39ff00bb4c7eb3e7ac7df00b36e76ffca431a100b1d23e014cc3f8200a907b8dead8f65d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨309,107644,0xb7ab396f21bb94f000000000000000000000000000000000000b507a8156f898b1000000000000000000000000000000000000ad952997ebd5ad600c15e7e041bf55b800bbb3b7f5167946300bf9759477225b7700b9e7bd2b171ca5700bd9b82bc49a6e6d00b7b5ed610621e4f00bb5b27bc780d3cf00b52a7122c67cfa300b786820ef3c37e200af6f5384f8a445400af060953708325300a50c37d09b3d714⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨376,107097,0xbd8ac45f1d4c74f00b7e8342977b1a7700bbccbdc4cd511a800b7124d6d6298d7a00b9d1f6330a20a5200b3eb45d824e3ecb00b7838858008367200b13ec1c128e2a3600b39af39d0a4f42000ab3990390baf12700ab06ea34ff2fe7e009fdbe38983b0790⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,107885,0xaff322fcd3fd23b00b10242ac2add04800b107f81b347d5ef00ad04b037bc1097900ad31c33681998f700ad4b71f996c917756a3d8d74d606c32700a71c6fe5838fbc600a77d80bb45eb6fb00b9c342caa3a9f8300b513b51686b63a300b9048d7c144221200b331adcb5ae34e200b7024bd5346d63f00b10bdbc57336e2f00b39dd9e1bbb79b900ad5bbe154bd7a9500af93c95bf929ef300a7b8e86ce46fc0500a713cf66dbbb0d6009d3d8f7d7502607⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,108699,0xad18ee62edc24c700ad2204b4ff775050000000000000000000a936be804cfb3cc00a969b62718e6bb60000000000000000000a1736c24987532600a3748b7e55ccc8a00b5f9aac888c6d9500b131d3e2ed6aa4a00b5223ef2d98fb3600af51769f59e42db00b31fbf3bfba8c1f00ad285ae1293c4b500afd71b077b11a3000a98bb49cc0c930000abfb4e1cb4445c500a50bd726d73106e00a359b367f5dcbf30099819a485cdf0ba⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨273,108723,0xa947e2d9b383ed1000000000000000000000000000000000000a58d567dea036dc0000000000000000000000000000000000009f2aef37200a03900b31c80004c4d0dc00ad55fec44037cc500b1472b0ed4cc3dd00ab7ab068f7fb5ee00af46af43781a4e700a94fec07c895a1d00ad0f5dcd6fa5a9000a5c1bd07d93aae300a92b4eec630090700a1105f1244c1090009f97d0c3bc5fb6f0095963db1e2cddc7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108736,0xaf44bdddf56b49800a983cc6307e4fdb00ad753821ef550a700a7ad0cd00480c8d00ab738a6e93deb0c00a57a3407f40dc3400a92feaee649870300a1e2eead6399bd100a53d6f8605f3a30009bd621327eccb9e009b9a6fe30e518740091550b919870a22⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109412,0xa178249f4bf7fa100a184f49de66b68700a18d81852fc3fb5009d81c4694eee175009dc3a22ee25def6009de8de7dbdecd220093e5b9b0e2ef2640097884d1756cd31b009908017d429a32e00ab689222334c9c100a5accad5c4d530d00a999c5b9ab9441300a3d3a328bf1c3c400a78fa39e7dfa07400a1932b14a82203000a53a341278adb18009f00228aaa6839e00a12a60338acd4810099330aee35fbaa50095dadd35be9e02300890b21ba5839be4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110103,0x9d89f27167f3dfb009d9751e94efca890000000000000000000999aec937ef38b60099e53a55dd19ed900000000000000000008f8b2ad5116496b00938f35fded57e1200a7799bf98a3ad6f00a1bf4cadcbd862500a5aaa2542c36573009fe54470f9f759e00a39ee7bfff42df3009da08487480a1e700a14a6e91772f99c009b0b041d15142e6009d4f1fed6a9538f009539fcb40c84f80008d91f8ceb3c5850007ffebf71c53efa7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110286,0x99a29e654a2e9ef00000000000000000000000000000000000095cac6af8c959f90000000000000000000000000000000000008b883c51c2c83fe00a387ccb03f40b49009dcfc15ffb6c66100a1ba039cb5270a5009bf682bf570b4f4009fad513aa70f5110099add44d65f7389009d548f40c099e3600970a552aba896ca009951585579526f2008fd1175102cf85d0083f02e8691aebeb00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110844,0x9f92dfcdc7912680099dbd73d6bfbcc9009dc2f5d2c88c1a60097fe4f42301e438009bae2b4293e5b770095a7e32b0df5d9100994575ff192ed0b0091d2f24ce53b222009514c257a5859130087c7d964b32cb8d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112912,0x9151818f7bf6b700091651ad1c8168a0009170339b9691a2b008bc8a8ba0c54f75008d33e0873bce30e008d5b0a303ddb7e2007f19a215f1f85010083586520df78a100083d777b5dc1bd85009b8ff6ca84d6f270095d4ad21bcbacee0099b43b696bbd26b0093e64886617698900978ac023f22e2ba009177c34366e8a7700950bcd1a12bd032008d73c7eae55deaa008f3ca8cc8ea08ff0085114bca7a0888c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115903,0x8d1e4402e590f89008d2e8378c90b2490000000000000000000875a3e45ee951660087eb44ad68ea922000000000000000000079a846ab6c4cbd2007f63212043ea29c0097710e4b5652d320091ab94399473b09009586caf34cf995a008facd8943caa65d009353b0cc3f14b5c008d39460edfdcd57008fbb8c206bdc801008922443fb5b7082008b1936ee6ff11dc008119d079b73b61e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118416,0x87e23072cb8da4a0000000000000000000000000000000000008338b3f9e37560b00000000000000000000000000000000000075b5800dd749afc0093401736baf9d17008d6f5d99a593d8c00914b4722de9e38b008b673a2758d2cda008f17e93a6229c960087f948857362ab4008b64b9c6ecc3a490083b40bc47328db00085e032da9dcbc10007ba88c8e173cc4c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120426,0x8f090d364ff814900892dee0c6c32c36008d0d39a38e2de94008720f8e4ecd0a960089bae24a4456f9f00838695f2c6b40f000870ee1e5c880592007f1ee97a6c806470081615a0942987d500730582bf27b839e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 44642541339529971316671835773870710934429420224290235862032830070

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
