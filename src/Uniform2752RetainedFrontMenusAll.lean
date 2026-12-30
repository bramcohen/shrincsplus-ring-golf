import Uniform2752RetainedFrontMenusCheck0
import Uniform2752RetainedFrontMenusCheck1
import Uniform2752RetainedFrontMenusCheck2
import Uniform2752RetainedFrontMenusCheck3

/-! Every column group passes its check. -/

namespace Uniform2752RetainedFrontMenus
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveColData Uniform2752RetainedFrontMain

theorem grp_ok (g : Nat) (hg : g < NG) : grpOK g = true := by
  have hc : g / 64 < 244 := by unfold NG at hg; omega
  have ht : g % 64 < 64 := Nat.mod_lt _ (by decide)
  have hgt : g = 64 * (g / 64) + g % 64 := (Nat.div_add_mod g 64).symm
  generalize g / 64 = c at hc hgt
  generalize g % 64 = t at ht hgt
  subst hgt
  rcases Nat.lt_or_ge c 122 with h122 | h122
  · rcases Nat.lt_or_ge c 61 with h61 | h61
    · rcases Nat.lt_or_ge c 30 with h30 | h30
      · rcases Nat.lt_or_ge c 15 with h15 | h15
        · rcases Nat.lt_or_ge c 7 with h7 | h7
          · rcases Nat.lt_or_ge c 3 with h3 | h3
            · rcases Nat.lt_or_ge c 1 with h1 | h1
              · obtain rfl : c = 0 := by omega
                exact gok0 t ht
              · rcases Nat.lt_or_ge c 2 with h2 | h2
                · obtain rfl : c = 1 := by omega
                  exact gok1 t ht
                · obtain rfl : c = 2 := by omega
                  exact gok2 t ht
            · rcases Nat.lt_or_ge c 5 with h5 | h5
              · rcases Nat.lt_or_ge c 4 with h4 | h4
                · obtain rfl : c = 3 := by omega
                  exact gok3 t ht
                · obtain rfl : c = 4 := by omega
                  exact gok4 t ht
              · rcases Nat.lt_or_ge c 6 with h6 | h6
                · obtain rfl : c = 5 := by omega
                  exact gok5 t ht
                · obtain rfl : c = 6 := by omega
                  exact gok6 t ht
          · rcases Nat.lt_or_ge c 11 with h11 | h11
            · rcases Nat.lt_or_ge c 9 with h9 | h9
              · rcases Nat.lt_or_ge c 8 with h8 | h8
                · obtain rfl : c = 7 := by omega
                  exact gok7 t ht
                · obtain rfl : c = 8 := by omega
                  exact gok8 t ht
              · rcases Nat.lt_or_ge c 10 with h10 | h10
                · obtain rfl : c = 9 := by omega
                  exact gok9 t ht
                · obtain rfl : c = 10 := by omega
                  exact gok10 t ht
            · rcases Nat.lt_or_ge c 13 with h13 | h13
              · rcases Nat.lt_or_ge c 12 with h12 | h12
                · obtain rfl : c = 11 := by omega
                  exact gok11 t ht
                · obtain rfl : c = 12 := by omega
                  exact gok12 t ht
              · rcases Nat.lt_or_ge c 14 with h14 | h14
                · obtain rfl : c = 13 := by omega
                  exact gok13 t ht
                · obtain rfl : c = 14 := by omega
                  exact gok14 t ht
        · rcases Nat.lt_or_ge c 22 with h22 | h22
          · rcases Nat.lt_or_ge c 18 with h18 | h18
            · rcases Nat.lt_or_ge c 16 with h16 | h16
              · obtain rfl : c = 15 := by omega
                exact gok15 t ht
              · rcases Nat.lt_or_ge c 17 with h17 | h17
                · obtain rfl : c = 16 := by omega
                  exact gok16 t ht
                · obtain rfl : c = 17 := by omega
                  exact gok17 t ht
            · rcases Nat.lt_or_ge c 20 with h20 | h20
              · rcases Nat.lt_or_ge c 19 with h19 | h19
                · obtain rfl : c = 18 := by omega
                  exact gok18 t ht
                · obtain rfl : c = 19 := by omega
                  exact gok19 t ht
              · rcases Nat.lt_or_ge c 21 with h21 | h21
                · obtain rfl : c = 20 := by omega
                  exact gok20 t ht
                · obtain rfl : c = 21 := by omega
                  exact gok21 t ht
          · rcases Nat.lt_or_ge c 26 with h26 | h26
            · rcases Nat.lt_or_ge c 24 with h24 | h24
              · rcases Nat.lt_or_ge c 23 with h23 | h23
                · obtain rfl : c = 22 := by omega
                  exact gok22 t ht
                · obtain rfl : c = 23 := by omega
                  exact gok23 t ht
              · rcases Nat.lt_or_ge c 25 with h25 | h25
                · obtain rfl : c = 24 := by omega
                  exact gok24 t ht
                · obtain rfl : c = 25 := by omega
                  exact gok25 t ht
            · rcases Nat.lt_or_ge c 28 with h28 | h28
              · rcases Nat.lt_or_ge c 27 with h27 | h27
                · obtain rfl : c = 26 := by omega
                  exact gok26 t ht
                · obtain rfl : c = 27 := by omega
                  exact gok27 t ht
              · rcases Nat.lt_or_ge c 29 with h29 | h29
                · obtain rfl : c = 28 := by omega
                  exact gok28 t ht
                · obtain rfl : c = 29 := by omega
                  exact gok29 t ht
      · rcases Nat.lt_or_ge c 45 with h45 | h45
        · rcases Nat.lt_or_ge c 37 with h37 | h37
          · rcases Nat.lt_or_ge c 33 with h33 | h33
            · rcases Nat.lt_or_ge c 31 with h31 | h31
              · obtain rfl : c = 30 := by omega
                exact gok30 t ht
              · rcases Nat.lt_or_ge c 32 with h32 | h32
                · obtain rfl : c = 31 := by omega
                  exact gok31 t ht
                · obtain rfl : c = 32 := by omega
                  exact gok32 t ht
            · rcases Nat.lt_or_ge c 35 with h35 | h35
              · rcases Nat.lt_or_ge c 34 with h34 | h34
                · obtain rfl : c = 33 := by omega
                  exact gok33 t ht
                · obtain rfl : c = 34 := by omega
                  exact gok34 t ht
              · rcases Nat.lt_or_ge c 36 with h36 | h36
                · obtain rfl : c = 35 := by omega
                  exact gok35 t ht
                · obtain rfl : c = 36 := by omega
                  exact gok36 t ht
          · rcases Nat.lt_or_ge c 41 with h41 | h41
            · rcases Nat.lt_or_ge c 39 with h39 | h39
              · rcases Nat.lt_or_ge c 38 with h38 | h38
                · obtain rfl : c = 37 := by omega
                  exact gok37 t ht
                · obtain rfl : c = 38 := by omega
                  exact gok38 t ht
              · rcases Nat.lt_or_ge c 40 with h40 | h40
                · obtain rfl : c = 39 := by omega
                  exact gok39 t ht
                · obtain rfl : c = 40 := by omega
                  exact gok40 t ht
            · rcases Nat.lt_or_ge c 43 with h43 | h43
              · rcases Nat.lt_or_ge c 42 with h42 | h42
                · obtain rfl : c = 41 := by omega
                  exact gok41 t ht
                · obtain rfl : c = 42 := by omega
                  exact gok42 t ht
              · rcases Nat.lt_or_ge c 44 with h44 | h44
                · obtain rfl : c = 43 := by omega
                  exact gok43 t ht
                · obtain rfl : c = 44 := by omega
                  exact gok44 t ht
        · rcases Nat.lt_or_ge c 53 with h53 | h53
          · rcases Nat.lt_or_ge c 49 with h49 | h49
            · rcases Nat.lt_or_ge c 47 with h47 | h47
              · rcases Nat.lt_or_ge c 46 with h46 | h46
                · obtain rfl : c = 45 := by omega
                  exact gok45 t ht
                · obtain rfl : c = 46 := by omega
                  exact gok46 t ht
              · rcases Nat.lt_or_ge c 48 with h48 | h48
                · obtain rfl : c = 47 := by omega
                  exact gok47 t ht
                · obtain rfl : c = 48 := by omega
                  exact gok48 t ht
            · rcases Nat.lt_or_ge c 51 with h51 | h51
              · rcases Nat.lt_or_ge c 50 with h50 | h50
                · obtain rfl : c = 49 := by omega
                  exact gok49 t ht
                · obtain rfl : c = 50 := by omega
                  exact gok50 t ht
              · rcases Nat.lt_or_ge c 52 with h52 | h52
                · obtain rfl : c = 51 := by omega
                  exact gok51 t ht
                · obtain rfl : c = 52 := by omega
                  exact gok52 t ht
          · rcases Nat.lt_or_ge c 57 with h57 | h57
            · rcases Nat.lt_or_ge c 55 with h55 | h55
              · rcases Nat.lt_or_ge c 54 with h54 | h54
                · obtain rfl : c = 53 := by omega
                  exact gok53 t ht
                · obtain rfl : c = 54 := by omega
                  exact gok54 t ht
              · rcases Nat.lt_or_ge c 56 with h56 | h56
                · obtain rfl : c = 55 := by omega
                  exact gok55 t ht
                · obtain rfl : c = 56 := by omega
                  exact gok56 t ht
            · rcases Nat.lt_or_ge c 59 with h59 | h59
              · rcases Nat.lt_or_ge c 58 with h58 | h58
                · obtain rfl : c = 57 := by omega
                  exact gok57 t ht
                · obtain rfl : c = 58 := by omega
                  exact gok58 t ht
              · rcases Nat.lt_or_ge c 60 with h60 | h60
                · obtain rfl : c = 59 := by omega
                  exact gok59 t ht
                · obtain rfl : c = 60 := by omega
                  exact gok60 t ht
    · rcases Nat.lt_or_ge c 91 with h91 | h91
      · rcases Nat.lt_or_ge c 76 with h76 | h76
        · rcases Nat.lt_or_ge c 68 with h68 | h68
          · rcases Nat.lt_or_ge c 64 with h64 | h64
            · rcases Nat.lt_or_ge c 62 with h62 | h62
              · obtain rfl : c = 61 := by omega
                exact gok61 t ht
              · rcases Nat.lt_or_ge c 63 with h63 | h63
                · obtain rfl : c = 62 := by omega
                  exact gok62 t ht
                · obtain rfl : c = 63 := by omega
                  exact gok63 t ht
            · rcases Nat.lt_or_ge c 66 with h66 | h66
              · rcases Nat.lt_or_ge c 65 with h65 | h65
                · obtain rfl : c = 64 := by omega
                  exact gok64 t ht
                · obtain rfl : c = 65 := by omega
                  exact gok65 t ht
              · rcases Nat.lt_or_ge c 67 with h67 | h67
                · obtain rfl : c = 66 := by omega
                  exact gok66 t ht
                · obtain rfl : c = 67 := by omega
                  exact gok67 t ht
          · rcases Nat.lt_or_ge c 72 with h72 | h72
            · rcases Nat.lt_or_ge c 70 with h70 | h70
              · rcases Nat.lt_or_ge c 69 with h69 | h69
                · obtain rfl : c = 68 := by omega
                  exact gok68 t ht
                · obtain rfl : c = 69 := by omega
                  exact gok69 t ht
              · rcases Nat.lt_or_ge c 71 with h71 | h71
                · obtain rfl : c = 70 := by omega
                  exact gok70 t ht
                · obtain rfl : c = 71 := by omega
                  exact gok71 t ht
            · rcases Nat.lt_or_ge c 74 with h74 | h74
              · rcases Nat.lt_or_ge c 73 with h73 | h73
                · obtain rfl : c = 72 := by omega
                  exact gok72 t ht
                · obtain rfl : c = 73 := by omega
                  exact gok73 t ht
              · rcases Nat.lt_or_ge c 75 with h75 | h75
                · obtain rfl : c = 74 := by omega
                  exact gok74 t ht
                · obtain rfl : c = 75 := by omega
                  exact gok75 t ht
        · rcases Nat.lt_or_ge c 83 with h83 | h83
          · rcases Nat.lt_or_ge c 79 with h79 | h79
            · rcases Nat.lt_or_ge c 77 with h77 | h77
              · obtain rfl : c = 76 := by omega
                exact gok76 t ht
              · rcases Nat.lt_or_ge c 78 with h78 | h78
                · obtain rfl : c = 77 := by omega
                  exact gok77 t ht
                · obtain rfl : c = 78 := by omega
                  exact gok78 t ht
            · rcases Nat.lt_or_ge c 81 with h81 | h81
              · rcases Nat.lt_or_ge c 80 with h80 | h80
                · obtain rfl : c = 79 := by omega
                  exact gok79 t ht
                · obtain rfl : c = 80 := by omega
                  exact gok80 t ht
              · rcases Nat.lt_or_ge c 82 with h82 | h82
                · obtain rfl : c = 81 := by omega
                  exact gok81 t ht
                · obtain rfl : c = 82 := by omega
                  exact gok82 t ht
          · rcases Nat.lt_or_ge c 87 with h87 | h87
            · rcases Nat.lt_or_ge c 85 with h85 | h85
              · rcases Nat.lt_or_ge c 84 with h84 | h84
                · obtain rfl : c = 83 := by omega
                  exact gok83 t ht
                · obtain rfl : c = 84 := by omega
                  exact gok84 t ht
              · rcases Nat.lt_or_ge c 86 with h86 | h86
                · obtain rfl : c = 85 := by omega
                  exact gok85 t ht
                · obtain rfl : c = 86 := by omega
                  exact gok86 t ht
            · rcases Nat.lt_or_ge c 89 with h89 | h89
              · rcases Nat.lt_or_ge c 88 with h88 | h88
                · obtain rfl : c = 87 := by omega
                  exact gok87 t ht
                · obtain rfl : c = 88 := by omega
                  exact gok88 t ht
              · rcases Nat.lt_or_ge c 90 with h90 | h90
                · obtain rfl : c = 89 := by omega
                  exact gok89 t ht
                · obtain rfl : c = 90 := by omega
                  exact gok90 t ht
      · rcases Nat.lt_or_ge c 106 with h106 | h106
        · rcases Nat.lt_or_ge c 98 with h98 | h98
          · rcases Nat.lt_or_ge c 94 with h94 | h94
            · rcases Nat.lt_or_ge c 92 with h92 | h92
              · obtain rfl : c = 91 := by omega
                exact gok91 t ht
              · rcases Nat.lt_or_ge c 93 with h93 | h93
                · obtain rfl : c = 92 := by omega
                  exact gok92 t ht
                · obtain rfl : c = 93 := by omega
                  exact gok93 t ht
            · rcases Nat.lt_or_ge c 96 with h96 | h96
              · rcases Nat.lt_or_ge c 95 with h95 | h95
                · obtain rfl : c = 94 := by omega
                  exact gok94 t ht
                · obtain rfl : c = 95 := by omega
                  exact gok95 t ht
              · rcases Nat.lt_or_ge c 97 with h97 | h97
                · obtain rfl : c = 96 := by omega
                  exact gok96 t ht
                · obtain rfl : c = 97 := by omega
                  exact gok97 t ht
          · rcases Nat.lt_or_ge c 102 with h102 | h102
            · rcases Nat.lt_or_ge c 100 with h100 | h100
              · rcases Nat.lt_or_ge c 99 with h99 | h99
                · obtain rfl : c = 98 := by omega
                  exact gok98 t ht
                · obtain rfl : c = 99 := by omega
                  exact gok99 t ht
              · rcases Nat.lt_or_ge c 101 with h101 | h101
                · obtain rfl : c = 100 := by omega
                  exact gok100 t ht
                · obtain rfl : c = 101 := by omega
                  exact gok101 t ht
            · rcases Nat.lt_or_ge c 104 with h104 | h104
              · rcases Nat.lt_or_ge c 103 with h103 | h103
                · obtain rfl : c = 102 := by omega
                  exact gok102 t ht
                · obtain rfl : c = 103 := by omega
                  exact gok103 t ht
              · rcases Nat.lt_or_ge c 105 with h105 | h105
                · obtain rfl : c = 104 := by omega
                  exact gok104 t ht
                · obtain rfl : c = 105 := by omega
                  exact gok105 t ht
        · rcases Nat.lt_or_ge c 114 with h114 | h114
          · rcases Nat.lt_or_ge c 110 with h110 | h110
            · rcases Nat.lt_or_ge c 108 with h108 | h108
              · rcases Nat.lt_or_ge c 107 with h107 | h107
                · obtain rfl : c = 106 := by omega
                  exact gok106 t ht
                · obtain rfl : c = 107 := by omega
                  exact gok107 t ht
              · rcases Nat.lt_or_ge c 109 with h109 | h109
                · obtain rfl : c = 108 := by omega
                  exact gok108 t ht
                · obtain rfl : c = 109 := by omega
                  exact gok109 t ht
            · rcases Nat.lt_or_ge c 112 with h112 | h112
              · rcases Nat.lt_or_ge c 111 with h111 | h111
                · obtain rfl : c = 110 := by omega
                  exact gok110 t ht
                · obtain rfl : c = 111 := by omega
                  exact gok111 t ht
              · rcases Nat.lt_or_ge c 113 with h113 | h113
                · obtain rfl : c = 112 := by omega
                  exact gok112 t ht
                · obtain rfl : c = 113 := by omega
                  exact gok113 t ht
          · rcases Nat.lt_or_ge c 118 with h118 | h118
            · rcases Nat.lt_or_ge c 116 with h116 | h116
              · rcases Nat.lt_or_ge c 115 with h115 | h115
                · obtain rfl : c = 114 := by omega
                  exact gok114 t ht
                · obtain rfl : c = 115 := by omega
                  exact gok115 t ht
              · rcases Nat.lt_or_ge c 117 with h117 | h117
                · obtain rfl : c = 116 := by omega
                  exact gok116 t ht
                · obtain rfl : c = 117 := by omega
                  exact gok117 t ht
            · rcases Nat.lt_or_ge c 120 with h120 | h120
              · rcases Nat.lt_or_ge c 119 with h119 | h119
                · obtain rfl : c = 118 := by omega
                  exact gok118 t ht
                · obtain rfl : c = 119 := by omega
                  exact gok119 t ht
              · rcases Nat.lt_or_ge c 121 with h121 | h121
                · obtain rfl : c = 120 := by omega
                  exact gok120 t ht
                · obtain rfl : c = 121 := by omega
                  exact gok121 t ht
  · rcases Nat.lt_or_ge c 183 with h183 | h183
    · rcases Nat.lt_or_ge c 152 with h152 | h152
      · rcases Nat.lt_or_ge c 137 with h137 | h137
        · rcases Nat.lt_or_ge c 129 with h129 | h129
          · rcases Nat.lt_or_ge c 125 with h125 | h125
            · rcases Nat.lt_or_ge c 123 with h123 | h123
              · obtain rfl : c = 122 := by omega
                exact gok122 t ht
              · rcases Nat.lt_or_ge c 124 with h124 | h124
                · obtain rfl : c = 123 := by omega
                  exact gok123 t ht
                · obtain rfl : c = 124 := by omega
                  exact gok124 t ht
            · rcases Nat.lt_or_ge c 127 with h127 | h127
              · rcases Nat.lt_or_ge c 126 with h126 | h126
                · obtain rfl : c = 125 := by omega
                  exact gok125 t ht
                · obtain rfl : c = 126 := by omega
                  exact gok126 t ht
              · rcases Nat.lt_or_ge c 128 with h128 | h128
                · obtain rfl : c = 127 := by omega
                  exact gok127 t ht
                · obtain rfl : c = 128 := by omega
                  exact gok128 t ht
          · rcases Nat.lt_or_ge c 133 with h133 | h133
            · rcases Nat.lt_or_ge c 131 with h131 | h131
              · rcases Nat.lt_or_ge c 130 with h130 | h130
                · obtain rfl : c = 129 := by omega
                  exact gok129 t ht
                · obtain rfl : c = 130 := by omega
                  exact gok130 t ht
              · rcases Nat.lt_or_ge c 132 with h132 | h132
                · obtain rfl : c = 131 := by omega
                  exact gok131 t ht
                · obtain rfl : c = 132 := by omega
                  exact gok132 t ht
            · rcases Nat.lt_or_ge c 135 with h135 | h135
              · rcases Nat.lt_or_ge c 134 with h134 | h134
                · obtain rfl : c = 133 := by omega
                  exact gok133 t ht
                · obtain rfl : c = 134 := by omega
                  exact gok134 t ht
              · rcases Nat.lt_or_ge c 136 with h136 | h136
                · obtain rfl : c = 135 := by omega
                  exact gok135 t ht
                · obtain rfl : c = 136 := by omega
                  exact gok136 t ht
        · rcases Nat.lt_or_ge c 144 with h144 | h144
          · rcases Nat.lt_or_ge c 140 with h140 | h140
            · rcases Nat.lt_or_ge c 138 with h138 | h138
              · obtain rfl : c = 137 := by omega
                exact gok137 t ht
              · rcases Nat.lt_or_ge c 139 with h139 | h139
                · obtain rfl : c = 138 := by omega
                  exact gok138 t ht
                · obtain rfl : c = 139 := by omega
                  exact gok139 t ht
            · rcases Nat.lt_or_ge c 142 with h142 | h142
              · rcases Nat.lt_or_ge c 141 with h141 | h141
                · obtain rfl : c = 140 := by omega
                  exact gok140 t ht
                · obtain rfl : c = 141 := by omega
                  exact gok141 t ht
              · rcases Nat.lt_or_ge c 143 with h143 | h143
                · obtain rfl : c = 142 := by omega
                  exact gok142 t ht
                · obtain rfl : c = 143 := by omega
                  exact gok143 t ht
          · rcases Nat.lt_or_ge c 148 with h148 | h148
            · rcases Nat.lt_or_ge c 146 with h146 | h146
              · rcases Nat.lt_or_ge c 145 with h145 | h145
                · obtain rfl : c = 144 := by omega
                  exact gok144 t ht
                · obtain rfl : c = 145 := by omega
                  exact gok145 t ht
              · rcases Nat.lt_or_ge c 147 with h147 | h147
                · obtain rfl : c = 146 := by omega
                  exact gok146 t ht
                · obtain rfl : c = 147 := by omega
                  exact gok147 t ht
            · rcases Nat.lt_or_ge c 150 with h150 | h150
              · rcases Nat.lt_or_ge c 149 with h149 | h149
                · obtain rfl : c = 148 := by omega
                  exact gok148 t ht
                · obtain rfl : c = 149 := by omega
                  exact gok149 t ht
              · rcases Nat.lt_or_ge c 151 with h151 | h151
                · obtain rfl : c = 150 := by omega
                  exact gok150 t ht
                · obtain rfl : c = 151 := by omega
                  exact gok151 t ht
      · rcases Nat.lt_or_ge c 167 with h167 | h167
        · rcases Nat.lt_or_ge c 159 with h159 | h159
          · rcases Nat.lt_or_ge c 155 with h155 | h155
            · rcases Nat.lt_or_ge c 153 with h153 | h153
              · obtain rfl : c = 152 := by omega
                exact gok152 t ht
              · rcases Nat.lt_or_ge c 154 with h154 | h154
                · obtain rfl : c = 153 := by omega
                  exact gok153 t ht
                · obtain rfl : c = 154 := by omega
                  exact gok154 t ht
            · rcases Nat.lt_or_ge c 157 with h157 | h157
              · rcases Nat.lt_or_ge c 156 with h156 | h156
                · obtain rfl : c = 155 := by omega
                  exact gok155 t ht
                · obtain rfl : c = 156 := by omega
                  exact gok156 t ht
              · rcases Nat.lt_or_ge c 158 with h158 | h158
                · obtain rfl : c = 157 := by omega
                  exact gok157 t ht
                · obtain rfl : c = 158 := by omega
                  exact gok158 t ht
          · rcases Nat.lt_or_ge c 163 with h163 | h163
            · rcases Nat.lt_or_ge c 161 with h161 | h161
              · rcases Nat.lt_or_ge c 160 with h160 | h160
                · obtain rfl : c = 159 := by omega
                  exact gok159 t ht
                · obtain rfl : c = 160 := by omega
                  exact gok160 t ht
              · rcases Nat.lt_or_ge c 162 with h162 | h162
                · obtain rfl : c = 161 := by omega
                  exact gok161 t ht
                · obtain rfl : c = 162 := by omega
                  exact gok162 t ht
            · rcases Nat.lt_or_ge c 165 with h165 | h165
              · rcases Nat.lt_or_ge c 164 with h164 | h164
                · obtain rfl : c = 163 := by omega
                  exact gok163 t ht
                · obtain rfl : c = 164 := by omega
                  exact gok164 t ht
              · rcases Nat.lt_or_ge c 166 with h166 | h166
                · obtain rfl : c = 165 := by omega
                  exact gok165 t ht
                · obtain rfl : c = 166 := by omega
                  exact gok166 t ht
        · rcases Nat.lt_or_ge c 175 with h175 | h175
          · rcases Nat.lt_or_ge c 171 with h171 | h171
            · rcases Nat.lt_or_ge c 169 with h169 | h169
              · rcases Nat.lt_or_ge c 168 with h168 | h168
                · obtain rfl : c = 167 := by omega
                  exact gok167 t ht
                · obtain rfl : c = 168 := by omega
                  exact gok168 t ht
              · rcases Nat.lt_or_ge c 170 with h170 | h170
                · obtain rfl : c = 169 := by omega
                  exact gok169 t ht
                · obtain rfl : c = 170 := by omega
                  exact gok170 t ht
            · rcases Nat.lt_or_ge c 173 with h173 | h173
              · rcases Nat.lt_or_ge c 172 with h172 | h172
                · obtain rfl : c = 171 := by omega
                  exact gok171 t ht
                · obtain rfl : c = 172 := by omega
                  exact gok172 t ht
              · rcases Nat.lt_or_ge c 174 with h174 | h174
                · obtain rfl : c = 173 := by omega
                  exact gok173 t ht
                · obtain rfl : c = 174 := by omega
                  exact gok174 t ht
          · rcases Nat.lt_or_ge c 179 with h179 | h179
            · rcases Nat.lt_or_ge c 177 with h177 | h177
              · rcases Nat.lt_or_ge c 176 with h176 | h176
                · obtain rfl : c = 175 := by omega
                  exact gok175 t ht
                · obtain rfl : c = 176 := by omega
                  exact gok176 t ht
              · rcases Nat.lt_or_ge c 178 with h178 | h178
                · obtain rfl : c = 177 := by omega
                  exact gok177 t ht
                · obtain rfl : c = 178 := by omega
                  exact gok178 t ht
            · rcases Nat.lt_or_ge c 181 with h181 | h181
              · rcases Nat.lt_or_ge c 180 with h180 | h180
                · obtain rfl : c = 179 := by omega
                  exact gok179 t ht
                · obtain rfl : c = 180 := by omega
                  exact gok180 t ht
              · rcases Nat.lt_or_ge c 182 with h182 | h182
                · obtain rfl : c = 181 := by omega
                  exact gok181 t ht
                · obtain rfl : c = 182 := by omega
                  exact gok182 t ht
    · rcases Nat.lt_or_ge c 213 with h213 | h213
      · rcases Nat.lt_or_ge c 198 with h198 | h198
        · rcases Nat.lt_or_ge c 190 with h190 | h190
          · rcases Nat.lt_or_ge c 186 with h186 | h186
            · rcases Nat.lt_or_ge c 184 with h184 | h184
              · obtain rfl : c = 183 := by omega
                exact gok183 t ht
              · rcases Nat.lt_or_ge c 185 with h185 | h185
                · obtain rfl : c = 184 := by omega
                  exact gok184 t ht
                · obtain rfl : c = 185 := by omega
                  exact gok185 t ht
            · rcases Nat.lt_or_ge c 188 with h188 | h188
              · rcases Nat.lt_or_ge c 187 with h187 | h187
                · obtain rfl : c = 186 := by omega
                  exact gok186 t ht
                · obtain rfl : c = 187 := by omega
                  exact gok187 t ht
              · rcases Nat.lt_or_ge c 189 with h189 | h189
                · obtain rfl : c = 188 := by omega
                  exact gok188 t ht
                · obtain rfl : c = 189 := by omega
                  exact gok189 t ht
          · rcases Nat.lt_or_ge c 194 with h194 | h194
            · rcases Nat.lt_or_ge c 192 with h192 | h192
              · rcases Nat.lt_or_ge c 191 with h191 | h191
                · obtain rfl : c = 190 := by omega
                  exact gok190 t ht
                · obtain rfl : c = 191 := by omega
                  exact gok191 t ht
              · rcases Nat.lt_or_ge c 193 with h193 | h193
                · obtain rfl : c = 192 := by omega
                  exact gok192 t ht
                · obtain rfl : c = 193 := by omega
                  exact gok193 t ht
            · rcases Nat.lt_or_ge c 196 with h196 | h196
              · rcases Nat.lt_or_ge c 195 with h195 | h195
                · obtain rfl : c = 194 := by omega
                  exact gok194 t ht
                · obtain rfl : c = 195 := by omega
                  exact gok195 t ht
              · rcases Nat.lt_or_ge c 197 with h197 | h197
                · obtain rfl : c = 196 := by omega
                  exact gok196 t ht
                · obtain rfl : c = 197 := by omega
                  exact gok197 t ht
        · rcases Nat.lt_or_ge c 205 with h205 | h205
          · rcases Nat.lt_or_ge c 201 with h201 | h201
            · rcases Nat.lt_or_ge c 199 with h199 | h199
              · obtain rfl : c = 198 := by omega
                exact gok198 t ht
              · rcases Nat.lt_or_ge c 200 with h200 | h200
                · obtain rfl : c = 199 := by omega
                  exact gok199 t ht
                · obtain rfl : c = 200 := by omega
                  exact gok200 t ht
            · rcases Nat.lt_or_ge c 203 with h203 | h203
              · rcases Nat.lt_or_ge c 202 with h202 | h202
                · obtain rfl : c = 201 := by omega
                  exact gok201 t ht
                · obtain rfl : c = 202 := by omega
                  exact gok202 t ht
              · rcases Nat.lt_or_ge c 204 with h204 | h204
                · obtain rfl : c = 203 := by omega
                  exact gok203 t ht
                · obtain rfl : c = 204 := by omega
                  exact gok204 t ht
          · rcases Nat.lt_or_ge c 209 with h209 | h209
            · rcases Nat.lt_or_ge c 207 with h207 | h207
              · rcases Nat.lt_or_ge c 206 with h206 | h206
                · obtain rfl : c = 205 := by omega
                  exact gok205 t ht
                · obtain rfl : c = 206 := by omega
                  exact gok206 t ht
              · rcases Nat.lt_or_ge c 208 with h208 | h208
                · obtain rfl : c = 207 := by omega
                  exact gok207 t ht
                · obtain rfl : c = 208 := by omega
                  exact gok208 t ht
            · rcases Nat.lt_or_ge c 211 with h211 | h211
              · rcases Nat.lt_or_ge c 210 with h210 | h210
                · obtain rfl : c = 209 := by omega
                  exact gok209 t ht
                · obtain rfl : c = 210 := by omega
                  exact gok210 t ht
              · rcases Nat.lt_or_ge c 212 with h212 | h212
                · obtain rfl : c = 211 := by omega
                  exact gok211 t ht
                · obtain rfl : c = 212 := by omega
                  exact gok212 t ht
      · rcases Nat.lt_or_ge c 228 with h228 | h228
        · rcases Nat.lt_or_ge c 220 with h220 | h220
          · rcases Nat.lt_or_ge c 216 with h216 | h216
            · rcases Nat.lt_or_ge c 214 with h214 | h214
              · obtain rfl : c = 213 := by omega
                exact gok213 t ht
              · rcases Nat.lt_or_ge c 215 with h215 | h215
                · obtain rfl : c = 214 := by omega
                  exact gok214 t ht
                · obtain rfl : c = 215 := by omega
                  exact gok215 t ht
            · rcases Nat.lt_or_ge c 218 with h218 | h218
              · rcases Nat.lt_or_ge c 217 with h217 | h217
                · obtain rfl : c = 216 := by omega
                  exact gok216 t ht
                · obtain rfl : c = 217 := by omega
                  exact gok217 t ht
              · rcases Nat.lt_or_ge c 219 with h219 | h219
                · obtain rfl : c = 218 := by omega
                  exact gok218 t ht
                · obtain rfl : c = 219 := by omega
                  exact gok219 t ht
          · rcases Nat.lt_or_ge c 224 with h224 | h224
            · rcases Nat.lt_or_ge c 222 with h222 | h222
              · rcases Nat.lt_or_ge c 221 with h221 | h221
                · obtain rfl : c = 220 := by omega
                  exact gok220 t ht
                · obtain rfl : c = 221 := by omega
                  exact gok221 t ht
              · rcases Nat.lt_or_ge c 223 with h223 | h223
                · obtain rfl : c = 222 := by omega
                  exact gok222 t ht
                · obtain rfl : c = 223 := by omega
                  exact gok223 t ht
            · rcases Nat.lt_or_ge c 226 with h226 | h226
              · rcases Nat.lt_or_ge c 225 with h225 | h225
                · obtain rfl : c = 224 := by omega
                  exact gok224 t ht
                · obtain rfl : c = 225 := by omega
                  exact gok225 t ht
              · rcases Nat.lt_or_ge c 227 with h227 | h227
                · obtain rfl : c = 226 := by omega
                  exact gok226 t ht
                · obtain rfl : c = 227 := by omega
                  exact gok227 t ht
        · rcases Nat.lt_or_ge c 236 with h236 | h236
          · rcases Nat.lt_or_ge c 232 with h232 | h232
            · rcases Nat.lt_or_ge c 230 with h230 | h230
              · rcases Nat.lt_or_ge c 229 with h229 | h229
                · obtain rfl : c = 228 := by omega
                  exact gok228 t ht
                · obtain rfl : c = 229 := by omega
                  exact gok229 t ht
              · rcases Nat.lt_or_ge c 231 with h231 | h231
                · obtain rfl : c = 230 := by omega
                  exact gok230 t ht
                · obtain rfl : c = 231 := by omega
                  exact gok231 t ht
            · rcases Nat.lt_or_ge c 234 with h234 | h234
              · rcases Nat.lt_or_ge c 233 with h233 | h233
                · obtain rfl : c = 232 := by omega
                  exact gok232 t ht
                · obtain rfl : c = 233 := by omega
                  exact gok233 t ht
              · rcases Nat.lt_or_ge c 235 with h235 | h235
                · obtain rfl : c = 234 := by omega
                  exact gok234 t ht
                · obtain rfl : c = 235 := by omega
                  exact gok235 t ht
          · rcases Nat.lt_or_ge c 240 with h240 | h240
            · rcases Nat.lt_or_ge c 238 with h238 | h238
              · rcases Nat.lt_or_ge c 237 with h237 | h237
                · obtain rfl : c = 236 := by omega
                  exact gok236 t ht
                · obtain rfl : c = 237 := by omega
                  exact gok237 t ht
              · rcases Nat.lt_or_ge c 239 with h239 | h239
                · obtain rfl : c = 238 := by omega
                  exact gok238 t ht
                · obtain rfl : c = 239 := by omega
                  exact gok239 t ht
            · rcases Nat.lt_or_ge c 242 with h242 | h242
              · rcases Nat.lt_or_ge c 241 with h241 | h241
                · obtain rfl : c = 240 := by omega
                  exact gok240 t ht
                · obtain rfl : c = 241 := by omega
                  exact gok241 t ht
              · rcases Nat.lt_or_ge c 243 with h243 | h243
                · obtain rfl : c = 242 := by omega
                  exact gok242 t ht
                · obtain rfl : c = 243 := by omega
                  exact gok243 t (by unfold NG at hg; omega)

end Uniform2752RetainedFrontMenus
